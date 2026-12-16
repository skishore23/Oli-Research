# Reproducing the union-closed frequency calculation

[Research draft](README.md) · [Argument](PROOF.md)

## Numerical replay

Download [certificate.zip from Shao and Zhou](https://github.com/Puniru01/frankl-4042/blob/89ce975f63f5c2d6680535bca9ca1281b4c7088a/certificate.zip) at commit `89ce975f63f5c2d6680535bca9ca1281b4c7088a`. Their archive supplies the underlying data and executable Python and C++ code. Review it and run in an isolated directory with Python 3.10 or newer, a C++17 compiler supporting 128-bit integers and UBSan, and an executable temporary directory. No search solver is required.

The expected SHA-256 of the archive is `d63b7a6ecab39c20d0a2e7b691bac3b1b0ffc04c6edf47bb51590fe44dc2116c`. The scripts check this digest before running the archive code.

From the repository root, set `ARCHIVE` to the absolute path of the downloaded file.

```sh
cd conjectures/frankl-union-closed/checks
python3 -B frankl_replay.py result.json "$ARCHIVE"
```

The [wrapper](checks/frankl_replay.py) recomputes the fraction, checks 290 final strip entries, passes the exact claimed value to the verifier and compares the reported target and table minima. It requires the rejection of the target increased by $10^{-7}$ and invokes the verifier with `--atoms`. That flag compiles and runs the upstream ten-atom checker. A full run may take several minutes.

The numerical output should end with these lines.

```text
PASS 2807841934391/6946335868782
Numerical replay matched the claim, group totals, and strip minima.
```

[Recorded checker output](checks/expected.txt) includes 1,763,800 original rectangle corners, 46 groups totalling 46,841,663 template pairs, and 637 moment bands across nine sectors. The counts concern finite inequalities used in the proof. They do not count families of sets.

The [inner verifier](checks/verify_new_bound.py) takes the archive as its first argument and an optional rational target as its second. Without `--atoms`, it assumes the original ten-atom inequalities. It embeds the new witnesses, substitutes an integer corner calculation and directed logarithm bounds, and collects the original scores before taking minima. Search and some upstream routines use floating-point proposals. Acceptance checks use rational or integer bounds.

### Additional cross-checks

From the same directory, run the following commands.

```sh
python3 -B mesh_audit.py result.json "$ARCHIVE"
python3 -B price_audit.py result.json "$ARCHIVE"
python3 -B tail_audit.py result.json "$ARCHIVE"
```

| Check | Scope | Expected result |
| --- | --- | --- |
| [Mesh](checks/mesh_audit.py) | Independently evaluate corners in both coordinate orders using the original sheets and separate entropy floors | 264 cases across eight middle strips and twelve late strips |
| [Prices](checks/price_audit.py) | Recompute both endpoints with the upstream plane routines | 240 rows, 13 with a negative mean multiplier, 535,560 endpoint checks |
| [Tail](checks/tail_audit.py) | Capture the upstream reserve and compare each band with its squared upper endpoint | 637 bands and the small-moment tests pass |

These scripts share the same source data. The [strip table](checks/strips.json) records all input and final intervals. For R6 the negative intervals are $[0.665,0.67]$ and $[0.67,0.70]$. The clock calculation uses the smaller margin. The resulting lower bound averaged over clock choices is approximately $7.606 \times 10^{-7}$.

## Lean replay

From the repository root, use the [pinned toolchain](../../formal/lean-toolchain) and the repository's mathlib dependency.

```sh
(cd formal && lake exe cache get)
python3 -B conjectures/frankl-union-closed/lean/check.py formal
```

The [replay script](lean/check.py) checks the statement digest, builds with strict settings, checks the axiom reports and invokes `leanchecker` separately. Compare the result with [the recorded replay](lean/expected.txt).

| Statement in [Scope.lean](lean/Scope.lean) | What is checked |
| --- | --- |
| Band interpolation | The interpolation remainder is nonnegative when the slopes are ordered. |
| Price shape | The piecewise function has the required convexity and concavity on the specified intervals. |
| Late branch | The two line estimates imply a bound for the selected branch. |
| Clock weighting | Given a nonnegative worst-case weighted sum, each allowed branch selection also has nonnegative weighted sum. |
| Global transfer | Assuming the aggregate entropy inequalities, the algebraic reduction and singleton dilution imply the claimed frequency estimate. |
| Exact bound | The parameter formula gives the stated fraction and exceeds the two cited fractions. |

The [audit](lean/Audit.lean) assembles these six statements. The reduction of arbitrary union-closed families to the aggregate inequalities, the upstream analysis and the numerical checks remain outside this Lean proof.
