"""Replay Oli's library contributions in a clean checkout of the selected project."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PINS = {
    "cam": "6845804b3844ac7b4eaf980163d8e2eec528b888",
    "econ": "724d366b23cd0010e1e9f6340ead47cbf77594a0",
    "info": "e891b3a0265bb8ac7682016c61268392a023d3d9",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_axioms(report, names):
    lines = report.splitlines()
    for name in names:
        prefix = f"'{name}' depends on axioms: ["
        if f"'{name}' does not depend on any axioms" in lines:
            continue
        matches = [s[len(prefix):-1] for s in lines if s.startswith(prefix) and s.endswith("]")]
        if len(matches) != 1 or set(matches[0].split(", ")) - ALLOWED:
            raise ValueError(f"Missing or unexpected axiom report for {name}: {matches}")


def replay(project, root, tmp):
    def read(*args):
        return subprocess.check_output(args, cwd=root, text=True).strip()

    if read("git", "rev-parse", "HEAD") != PINS[project] or read("git", "status", "--porcelain"):
        raise ValueError(f"Use a clean {project} checkout at {PINS[project]}")
    toolchain = (root / "lean-toolchain").read_text().strip().split(":v")[-1]
    version = read("lake", "env", "lean", "--version")
    print(project, PINS[project], version, flush=True)
    if f"version {toolchain}," not in version:
        raise ValueError(f"Expected Lean {toolchain}")
    modules = {
        "cam": ["CamCombi.GraphTheory.ExampleSheet1"],
        "econ": ["EconCSLib.GameTheory.CoalitionalGame.Shapley" + suffix
                 for suffix in ("Value", "Uniqueness")],
        "info": ["LeanInfoTheory.Shannon.SemanticBridge.FiniteFamily",
                 "Mathlib.Probability.Distributions.Uniform"],
    }[project]
    subprocess.run(["lake", "build", *modules], cwd=root, check=True)
    lib = read("lake", "env", "printenv", "LEAN_PATH")
    env = dict(os.environ, LEAN_PATH=str(tmp) + os.pathsep + lib)
    bin_dir = Path(read("lake", "env", "lean", "--print-prefix")) / "bin"

    def kernel(module):
        subprocess.run([bin_dir / "leanchecker", "-v", module], cwd=tmp, env=env, check=True)

    def compile_test(module, names=(), source=None):
        if source is None:
            source = (HERE / (module + ".lean")).read_text()
        (tmp / (module + ".lean")).write_text(source)
        cmd = [bin_dir / "lean", "-DwarningAsError=true", "-DautoImplicit=false",
               "-o", module + ".olean", module + ".lean"]
        proc = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE, text=True)
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
        check_axioms(proc.stdout, names)
        kernel(module)

    if project == "cam":
        sheet = (root / "CamCombi/GraphTheory/ExampleSheet1.lean").read_text()
        names = ["GraphTheory.ES1." + n for n in ("q13", "q14_part1", "q14_part2", "q14_part3")]
        controls = ["GraphTheory.ES1.repeatedRow", "GraphTheory.ES1.originalConclusion"]

        def reports(items):
            return "".join(f"#print axioms {n}\n" for n in items)

        compile_test("SheetCheck", names, "import " + modules[0] + "\n" + reports(names))
        # Keep the sheet's imports, options and namespaces. Omit unrelated exercises.
        isolated = (sheet[:sheet.index("/-!\n### Question 1\n")] +
                    sheet[sheet.index("def IsLatin "):sheet.index("/-!\n### Question 15")] +
                    (HERE / "LatinControl.lean").read_text() +
                    "end ES1\nend GraphTheory\n" + reports(names + controls))
        compile_test("Exercises", names + controls, isolated)
    elif project == "econ":
        for module in modules:
            subprocess.run([bin_dir / "lean", "-DwarningAsError=true",
                            module.replace(".", "/") + ".lean"], cwd=root, env=env, check=True)
            kernel(module)
        compile_test("CoreCheck", ["CoalitionalGame." + n for n in (
            "marginalContrib_mono_of_isConvex", "shapleyValue_mem_core_of_isConvex",
            "core_nonempty_of_isConvex")])
        compile_test("Scope")
        compile_test("Audit", ["CoalitionalGame." + n for n in (
            "unanimityGame_isNullPlayer", "unanimityGame_areSymmetric", "payoff_unanimityGame",
            "shapleyValue_satisfiesSymmetry", "shapleyValue_satisfiesNullPlayer",
            "shapleyValue_satisfiesAdditivity", "unanimityGame_induction", "shapleyValue_unique",
            "shapleyValue_iff")] + ["meetsTarget", "emptyPlayers", "signedPrize"])
    else:
        compile_test("Recovery", ["DeviceExample." + n for n in (
            "recover_iff", "copy_recovers", "independent_fails")])
    print("REPLAY_OK", project)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", choices=PINS)
    parser.add_argument("checkout", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        replay(args.project, args.checkout.resolve(), Path(folder))
