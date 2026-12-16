"""Check the proposed Cycle 03 union-closed frequency bound (11233338447/27789284894).

Run python3 -B frankl_replay.py result.json /path/to/certificate.zip
Pass --no-atoms to skip recompiling/running the unchanged upstream C++17 ten-atom checker.
Requires Python 3.10+, C++17 with __int128 and UBSan (for --atoms), and an executable
temporary directory. This checks arithmetic and runs the pinned numerical code.
It does not check Lean or prove the analytic implications.
"""
import argparse
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ARCHIVE = "d63b7a6ecab39c20d0a2e7b691bac3b1b0ffc04c6edf47bb51590fe44dc2116c"
CHECKER = "9b86eb4f94f1cb28de2f9844e8c03117b36edb4495cd44cde7d58e058a95f88a"
LONG = F(2126275533073, 5260386890946)
SZ = F(2807169, 6944990)
CYCLE02 = F(2807841934391, 6946335868782)
TARGET = F(11233338447, 27789284894)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def pinned(path, expected):
    content = path.read_bytes()
    require(hashlib.sha256(content).hexdigest() == expected, f"Hash mismatch for {path.name}")
    return content


def parameters(data):
    def fraction(key):
        a, b = data[key + "_num"], data[key + "_den"]
        require(type(a) is int and type(b) is int and b > 0, key)
        return F(a, b)

    s = fraction("s")
    gamma = fraction("gamma")
    c = fraction("c")
    rho = fraction("rho")
    alpha = fraction("alpha")
    k = F(".765") + gamma + F(1, 2)
    rate = rho + (2 * s - 1) * alpha
    delta = rate / (k + alpha)
    nu = 1 - F(1, 2) / (k + alpha)

    require((s, gamma, c, rho, alpha) == (F(".5958"), F(".124"), F(".1316"), F(".000002"), F(".00057675")), "Constants")
    require(fraction("bound") == TARGET == (1 - s) / (1 - delta), "Wrong target in result.json")
    require(fraction("delta") == delta and fraction("nu") == nu, "delta/nu")
    require(TARGET > CYCLE02 > LONG > SZ, "Comparison order")
    require(F(data["gain_over_cycle02"]) == TARGET - CYCLE02, "gain_over_cycle02")
    require(F(data["gain_over_long"]) == TARGET - LONG, "gain_over_long")
    require(F(data["gain_over_shao_zhou"]) == TARGET - SZ, "gain_over_shao_zhou")
    require(data["verifier_script"] == "verify_new_bound.py", "Wrong verifier")
    require(data["upstream_sha256"] == ARCHIVE, "Wrong archive")
    require(data["verifier_sha256"] == CHECKER, "Wrong checker digest")
    require(F(data["negative_target"]) == TARGET + F(1, 10**7), "Wrong negative control")

    b = data["bottlenecks"]
    d = {lbl: F(b[lbl]["residual"]) for lbl in ("M", "R1", "R2", "R3", "R4", "R5", "R6", "R7")}
    clock = 16 * d["R1"] + min(d["R2"], d["R3"]) + min(d["R4"], d["R5"]) + 2 * min(d["R6"], d["R7"])
    require(d["M"] > 0 and clock == F(data["clock_times_20"]) > 0, "Global clock score")
    tail = F(b["tail"]["minimum_endpoint_ratio"])
    require(tail > alpha, "Tail endpoint ratio")
    return d, clock, tail


def check_output(log, summary, check_atoms):
    d, clock, tail = summary
    lines = log.strip().splitlines()
    require(lines[-1] == f"PASS {TARGET}", "Verifier output and claim disagree")
    if check_atoms:
        groups = re.findall(r"^group([0-9]{3})[.]txt ([0-9]+) template pairs checked[.]$", log, re.M)
        require([int(i) for i, _ in groups] == list(range(46)), "Missing or repeated groups")
        require(sum(int(n) for _, n in groups) == 46841663, "Wrong pair total")
    for lbl in ("M", "R1", "R2", "R3", "R4", "R5", "R6", "R7"):
        matched = [line for line in lines if line.startswith(f"{lbl} ") and " minimum " in line]
        require(len(matched) == 1 and F(matched[0].split(" minimum ")[1].split()[0]) == d[lbl], f"Unmatched {lbl}")
    clocks = [line for line in lines if line.startswith("Clock x20 ")]
    require(len(clocks) == 1 and F(clocks[0].split()[2]) == clock, "Clock mismatch")
    tails = [line for line in lines if line.startswith("Tail minimum ")]
    require(len(tails) == 1 and F(tails[0].split()[2]) == tail, "Tail mismatch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("result", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--no-atoms", action="store_true", help="Skip upstream C++17 ten-atom replay")
    args = parser.parse_args()
    data = json.loads(args.result.read_bytes())
    root = args.result.resolve().parent
    summary = parameters(data)
    code = pinned(root / "verify_new_bound.py", CHECKER)
    archive = pinned(args.archive, ARCHIVE)
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        program = folder / "verify_new_bound.py"
        source = folder / "certificate.zip"
        program.write_bytes(code)
        source.write_bytes(archive)
        base = [sys.executable, "-IBS", "-u", str(program), str(source)]
        bad = subprocess.run(
            base + ["--target", str(TARGET + F(1, 10**7))],
            capture_output=True,
            text=True,
        )
        require(bad.returncode != 0 and "ArithmeticError: target too high" in bad.stderr, "Rejection")
        cmd = base + ["--target", str(TARGET)]
        if not args.no_atoms:
            cmd.append("--atoms")
            print(f"Replaying {TARGET} with --atoms", flush=True)
        else:
            print(f"Replaying {TARGET} without --atoms", flush=True)
        run = subprocess.run(cmd, stdout=subprocess.PIPE, text=True, check=True)
        check_output(run.stdout, summary, check_atoms=not args.no_atoms)
        print(run.stdout, end="")
        print("Numerical replay matched the claim, parameters, clock sum, and table minima.")


if __name__ == "__main__":
    main()
