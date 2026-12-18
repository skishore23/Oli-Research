"""Cross-check the R port. Usage: python3 -IB check.py /path/to/viridis-canon"""
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CANON = Path(sys.argv[1]).resolve()
PINS = {
    "series/SSBC/function.json": "a6985f9bb0d0861ccefb43bff3ae5d64a60f526369fcc461cf71bd7d5955731c",
    "series/SSBC/runner.py": "c6bee96321726dc4e3572d9f87ed89e39d28b92463a5ceb1ecda4b1826308400",
    "os/lib/viridis_fn.py": "1d766c2c683e0ae9c06b900d28eccd60c3899040dbe1e74476fead7c73db1c17",
    "os/parity/app-398b177-fuzz.json": "2a020124fc056271a58bbea4decde97d7c5ff8b87d6cd2b55e9691733e386874",
}
if not __debug__:
    raise RuntimeError("Run without Python optimization")


def exact_checks(d, s, edges, ref):
    """Two independent checks on tiny integer networks."""
    # Direct routing: choose how much of each demand comes from supply 0.
    def feasible(a, b):
        flows = ((a, b), (d[0] - a, d[1] - b))
        return all(sum(row) <= s[j] and all(
            not v or (j, i) in edges for i, v in enumerate(row)
        ) for j, row in enumerate(flows))

    full = any(feasible(a, b) for a in range(d[0]+1) for b in range(d[1]+1))
    cuts = {}
    for sites in [(0,), (1,), (0, 1)]:
        sources = {j for j, i in edges if i in sites}
        cuts[sites] = Fraction(sum(s[j] for j in sources), sum(d[i] for i in sites))
    theta = min(Fraction(1), *cuts.values())
    assert full == (theta == 1) == ref["full_fulfillment_feasible"]
    assert abs(Fraction(ref["common_fulfillment_fraction"]) - theta) < Fraction(1, 10**12)
    if theta < 1:
        assert tuple(ref["bottleneck_site_indices"]) == min(k for k, v in cuts.items() if v == theta)


def vector(values, integer=False):
    if not values:
        return "integer(0)" if integer else "numeric(0)"
    return "c(" + ",".join(f"{x}L" if integer else float(x).hex() for x in values) + ")"


def comparison(inputs, output):
    pairs = "list(" + ",".join(vector(e) for e in inputs["edges"]) + ")"
    call = f'f({vector(inputs["demands"])},{vector(inputs["supplies"])},{pairs})'
    if output is None:
        return f'stopifnot(inherits(try({call}, silent=TRUE),"try-error"))'
    fields = []
    for key, value in output.items():
        if isinstance(value, bool):
            literal = str(value).upper()
        elif isinstance(value, list):
            literal = vector(value, True)
        elif isinstance(value, str):
            literal = json.dumps(value)
        else:
            literal = float(value).hex()
        fields.append(f"{key}={literal}")
    return f'stopifnot(identical({call},list({",".join(fields)})))'


def main():
    for filename, digest in PINS.items():
        if sha256((CANON / filename).read_bytes()).hexdigest() != digest:
            raise ValueError(f"upstream input changed: {filename}")
    manifest = json.loads((CANON / "series/SSBC/function.json").read_text())
    corpus = json.loads((CANON / "os/parity/app-398b177-fuzz.json").read_text())
    checks = ['source("seed_source_bottleneck.R")', 'f <- seed_source_bottleneck']
    with tempfile.TemporaryDirectory() as temp:
        # Import only the two hash-checked Python files from an isolated directory.
        for filename in PINS:
            if filename.endswith(".py"):
                (Path(temp) / Path(filename).name).write_bytes((CANON / filename).read_bytes())
        sys.path.insert(0, temp)
        import runner
        example = manifest["example"]
        assert runner.run(example["inputs"]) == example["expected_outputs"]
        checks.append(comparison(example["inputs"], example["expected_outputs"]))
        valid = invalid = 0
        for case in corpus["cases"]:
            if case["id"] != manifest["id"]:
                continue
            result = case["result"]
            try:
                response = runner.run(case["inputs"])
            except runner.InputError:
                assert not result["ok"]
                invalid += 1
                response = None
            else:
                assert result["ok"] and result["output"] == response
                valid += 1
            checks.append(comparison(case["inputs"], response))
        assert (valid, invalid) == (93, 7)
        count = 0
        for d in product(range(1, 4), repeat=2):
            for s in product(range(4), repeat=2):
                for mask in range(16):
                    edges = [divmod(k, 2) for k in range(4) if mask & (1 << k)]
                    inputs = dict(demands=d, supplies=s, edges=edges)
                    expected = runner.run(inputs)
                    exact_checks(d, s, edges, expected)
                    checks.append(comparison(inputs, expected))
                    count += 1
        assert count == 2304
        extra = [
            ([1], [1], []),
            ([4, 4], [3, 10], [(0, 0), (0, 0), (1, 1)]),
            ([1], [1]*40, [(39, 0)]),
            ([8192], [1], [(0, 0)]),
            ([1, 2, 1], [1, 1], [(0, 0), (0, 2), (1, 1)]),
            ([1]*20, [1], [(0, i) for i in range(20)]),
        ]
        for d, s, edges in extra:
            inputs = dict(demands=d, supplies=s, edges=edges)
            checks.append(comparison(inputs, runner.run(inputs)))
        for gap in range(3):
            inputs = dict(demands=[2**40], supplies=[2**40-gap], edges=[(0, 0)])
            expected = runner.run(inputs)
            assert expected["full_fulfillment_feasible"] == (gap <= 1)
            checks.append(comparison(inputs, expected))
            print("shortfall", gap, "exact", gap == 0, "runner", expected["full_fulfillment_feasible"],
                  "reported fraction", expected["common_fulfillment_fraction"], flush=True)
        path = Path(temp) / "compare.R"
        path.write_text("\n".join(checks) + "\n")
        for script in (ROOT / "tests.R", path):
            subprocess.run(["Rscript", "--vanilla", str(script)], cwd=ROOT, check=True, timeout=600)
        print("PASS: published example, 93 valid and 7 rejected fixtures, 2304 small networks,"
              " 6 edge cases and 3 tolerance controls")


if __name__ == "__main__":
    main()
