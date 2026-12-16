"""Compile, axiom-audit, and kernel-replay the ADR-FRANKL-003 Lean 4 modules."""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

SOURCE = Path(__file__).resolve().parent
DEFAULT_FORMAL = SOURCE.parents[2] / "formal"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PINNED_SCOPE_SHA256: str | None = "3310a65ca192ab9373b02be8554265c8bc43754c5faf0dee0b9228e41b7a5431"


def _resolve_bin_dir(formal: Path, lean_bin: Path | None = None) -> Path:
    if lean_bin is not None:
        return lean_bin.resolve()
    if os.environ.get("LEAN_BIN"):
        return Path(os.environ["LEAN_BIN"]).resolve()
    found_lake = shutil.which("lake")
    if found_lake:
        prefix = subprocess.check_output(
            [found_lake, "env", "lean", "--print-prefix"], cwd=formal, text=True
        ).strip()
        return Path(prefix) / "bin"
    found_lean = shutil.which("lean")
    if found_lean:
        return Path(found_lean).resolve().parent
    elan_bin = Path.home() / ".elan" / "bin"
    if (elan_bin / "lake").exists():
        prefix = subprocess.check_output(
            [str(elan_bin / "lake"), "env", "lean", "--print-prefix"], cwd=formal, text=True
        ).strip()
        return Path(prefix) / "bin"
    raise FileNotFoundError("Could not find Lean toolchain; set LEAN_BIN or pass --lean-bin")


def _lean_path(formal: Path, work: Path) -> str:
    packages = sorted((formal / ".lake" / "packages").glob("*/.lake/build/lib/lean"))
    if not packages:
        raise FileNotFoundError(f"No built Lake packages under {formal / '.lake' / 'packages'}")
    return os.pathsep.join(str(p) for p in [work, *packages])


def run_check(formal: Path, work: Path, lean_bin: Path | None = None) -> None:
    os.environ.setdefault("LEAN_NUM_THREADS", "4")
    bin_dir = _resolve_bin_dir(formal, lean_bin)
    version = subprocess.check_output(
        [str(bin_dir / "lean"), "--short-version"], text=True
    ).strip()
    toolchain = (formal / "lean-toolchain").read_text().strip()
    print(f"Lean {version} ({toolchain})", flush=True)
    if toolchain != "leanprover/lean4:v" + version:
        raise ValueError(f"Lean version mismatch: {toolchain} vs {version}")

    env = dict(
        os.environ,
        LEAN_PATH=_lean_path(formal, work),
        PATH=str(bin_dir) + os.pathsep + os.environ.get("PATH", ""),
    )
    lean = [str(bin_dir / "lean"), "-DwarningAsError=true", "-DautoImplicit=false"]
    modules = ["Scope", "FranklCycle03", "Audit"]
    for name in [*modules, "Report"]:
        fname = f"{name}.lean"
        data = (SOURCE / fname).read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        print(f"{digest}  {fname}", flush=True)
        if name == "Scope" and PINNED_SCOPE_SHA256 is not None and digest != PINNED_SCOPE_SHA256:
            raise ValueError(f"Scope.lean digest changed: {digest} != {PINNED_SCOPE_SHA256}")
        code_only = re.sub(r"/-.*?-/", "", data.decode("utf-8"), flags=re.S)
        code_only = re.sub(r"--[^\n]*", "", code_only)
        if re.search(r"\b(native_decide|sorry|admit)\b", code_only):
            raise ValueError(f"Forbidden construct found in {fname}")
        (work / fname).write_bytes(data)
        if name in modules:
            subprocess.run([*lean, "-o", f"{name}.olean", fname], cwd=work, env=env, check=True)

    report = subprocess.run(
        [*lean, "Report.lean"],
        cwd=work,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    print(report.stdout, flush=True)
    if report.stderr:
        print(report.stderr, file=sys.stderr, flush=True)
    report.check_returncode()

    expected_names = [
        "FranklCycle03Proof.curvature_recovery_thm",
        "FranklCycle03Proof.three_piece_plane_thm",
        "FranklCycle03Proof.tail_endpoint_thm",
        "FranklCycle03Proof.grouped_price_envelope_thm",
        "FranklCycle03Proof.signed_clock_and_transfer_thm",
        "FranklCycle03Proof.exact_cycle03_bound_thm",
        "meetsAllTargets",
    ]
    lines = [line.strip() for line in report.stdout.splitlines() if line.strip()]
    if len(lines) != len(expected_names):
        raise ValueError(f"Expected {len(expected_names)} axiom lines, got {len(lines)}")
    for name, line in zip(expected_names, lines):
        prefix_none = f"'{name}' does not depend on any axioms"
        prefix_some = f"'{name}' depends on axioms: ["
        if line == prefix_none:
            continue
        if not line.startswith(prefix_some) or not line.endswith("]"):
            raise ValueError(f"Unexpected axiom line for {name}: {line}")
        axioms = {a.strip() for a in line[len(prefix_some) : -1].split(",") if a.strip()}
        if not axioms <= ALLOWED_AXIOMS:
            raise ValueError(f"Disallowed axioms for {name}: {axioms - ALLOWED_AXIOMS}")

    for module in modules:
        subprocess.run(
            [str(bin_dir / "leanchecker"), "-v", module],
            cwd=work,
            env=dict(env, LEAN_NUM_THREADS="1"),
            check=True,
        )
    print(f"REPLAY_OK {version}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal", nargs="?", default=str(DEFAULT_FORMAL))
    parser.add_argument("--lean-bin", default=None)
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        run_check(
            Path(args.formal).resolve(),
            Path(folder),
            lean_bin=Path(args.lean_bin).resolve() if args.lean_bin else None,
        )
