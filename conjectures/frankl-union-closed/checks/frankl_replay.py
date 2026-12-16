"""Check the proposed union-closed frequency bound.

Run python3 frankl_replay.py result.json /path/to/certificate.zip
Requires Python 3.10+, C++17 with __int128 and UBSan, and an executable
temporary directory. This checks arithmetic and runs the pinned numerical
code. It does not check Lean or prove the analytic implications.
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
CHECKER = "0c62fb5f81bb1651a1ea9f310628d31a9e07ba3b879cba6c838f132da6c3d524"
STRIPS = "5478d83ff838663ca35c9897b0d2f75ee46aa7bf76b17bf516bb49dbe7e28cf0"
LONG = F(2126275533073, 5260386890946)
SZ = F(2807169, 6944990)
TARGET = F(2807841934391, 6946335868782)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def pinned(path, expected):
    content = path.read_bytes()
    require(hashlib.sha256(content).hexdigest() == expected, f"Hash mismatch for {path.name}")
    return content


def parameters(data):
    def fraction(key):
        a, b = data[key + '_num'], data[key + '_den']
        require(type(a) is int and type(b) is int and b > 0, key)
        return F(a, b)
    s, k, rho, alpha = map(F, ('.5958', '1.389', '.000002', '.000332971'))
    rate = rho + (2*s-1)*alpha
    delta = rate/(k+alpha)
    require(fraction('bound') == TARGET == (1-s)/(1-delta), "Wrong target in result.json")
    require(fraction('alpha') == alpha and fraction('delta') == delta, "Parameters")
    require(fraction('nu') == 1-F(1, 2)/(k+alpha), "nu")
    require(TARGET > LONG > SZ and F(data['gain_over_long']) == TARGET-LONG, "Comparison")
    require(data['verifier_script'] == 'verify_new_bound.py', "Wrong verifier")
    require(data['upstream_sha256'] == ARCHIVE, "Wrong archive")
    require(F(data['negative_target']) == TARGET+F(1, 10**7), "Wrong negative control")
    return alpha, rate


def accounting(data, strips):
    alpha, rate = parameters(data)
    rows = []
    n = 0
    for i, label in enumerate(['M'] + ['R'+str(j) for j in range(1, 8)]):
        start, end = (F('.12'), F('.58')) if i == 0 else (F('.58'), F('.70'))
        table = []
        for raw in strips[label]['new_residual_lo_hi_score_rate_ratio']:
            val, lo, hi, score, ratio, coefficient = map(F, raw)
            require(start == lo < hi <= end and score == hi*ratio, f"Strip {label}")
            lam = F('.967') if hi <= F('.395') else F('.964024')
            require(lam == coefficient and val == score-hi*(rate+alpha*(1-lam)), "Residual")
            table.append((val, lo, hi))
            start = hi
            n += 1
        require(start == end, f"Coverage {label}")
        d = data['bottlenecks'][label]
        require(min(table) == tuple(F(d[k]) for k in ('residual','lo','hi')), f"Minimum {label}")
        rows.append(min(table))
    d = [r[0] for r in rows]
    clock = 16*d[1]+min(d[2:4])+min(d[4:6])+2*min(d[6:8])
    require(n == 290 and d[0] > 0 and clock > 0, "Global score")
    tail = F(data['bottlenecks']['tail']['gap_over_hi_squared'])
    require(tail >= alpha, "Tail margin")
    return rows, clock, tail


def check_output(log, summary):
    rows, clock, tail = summary
    lines = log.strip().splitlines()
    require(lines[-1] == f'PASS {TARGET}', "Verifier output and claim disagree")
    groups = re.findall(r'^group([0-9]{3})[.]txt ([0-9]+) template pairs checked[.]$', log, re.M)
    require([int(i) for i, _ in groups] == list(range(46)), "Missing or repeated groups")
    require(sum(int(n) for _, n in groups) == 46841663, "Wrong pair total")
    require('1763800 corners checked.' in lines, "Corner count")
    for i, (val, lo, hi) in enumerate(rows):
        require(f'table {i} {val} {lo} {hi}' in lines, f'Unmatched table {i}')
    require(f'clock x20 {clock}' in lines, "Clock mismatch")
    tails = [line for line in lines if line.startswith('Tail minimum ')]
    require(len(tails) == 1 and F(tails[0].split()[2]) == tail, "Tail mismatch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('result', type=Path)
    parser.add_argument('archive', type=Path)
    args = parser.parse_args()
    data = json.loads(args.result.read_bytes())
    root = args.result.resolve().parent
    summary = accounting(data, json.loads(pinned(root/'strips.json', STRIPS)))
    code = pinned(root/'verify_new_bound.py', CHECKER)
    archive = pinned(args.archive, ARCHIVE)
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        program = folder/'verify_new_bound.py'
        source = folder/'certificate.zip'
        program.write_bytes(code)
        source.write_bytes(archive)
        base = [sys.executable, '-IBS', '-u', str(program), str(source)]
        bad = subprocess.run(base+[str(TARGET+F(1,10**7))], capture_output=True, text=True)
        require(bad.returncode != 0 and 'ArithmeticError: target too high' in bad.stderr, "Rejection")
        print(f"Replaying {TARGET} with --atoms", flush=True)
        run = subprocess.run(base+[str(TARGET), '--atoms'], stdout=subprocess.PIPE, text=True, check=True)
        check_output(run.stdout, summary)
        print(run.stdout, end='')
        print("Numerical replay matched the claim, group totals, and strip minima.")


if __name__ == '__main__':
    main()
