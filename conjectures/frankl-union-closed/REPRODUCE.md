# Reproducing the Cycle 03 union-closed frequency calculation

[Research draft](README.md) · [Manuscript and proof](PROOF.md)

## Numerical replay

Download [certificate.zip from Shao and Zhou](https://github.com/Puniru01/frankl-4042/blob/89ce975f63f5c2d6680535bca9ca1281b4c7088a/certificate.zip) at commit `89ce975f63f5c2d6680535bca9ca1281b4c7088a`. Their archive supplies the underlying data and executable Python and C++ code. Review it and run in an isolated directory with Python 3.10 or newer, a C++17 compiler supporting 128-bit integers and UBSan (for `--atoms`), and an executable temporary directory. No search solver is required.

The expected SHA-256 of the archive is `d63b7a6ecab39c20d0a2e7b691bac3b1b0ffc04c6edf47bb51590fe44dc2116c`. Both scripts check this digest before executing any archive code.

From the repository root, set `ARCHIVE` to the absolute path of the downloaded file.

```sh
cd conjectures/frankl-union-closed/checks
python3 -B frankl_replay.py result.json "$ARCHIVE"
```

Pass `--no-atoms` to skip recompiling and replaying the unchanged 46,841,663 upstream C++17 ten-atom template pairs (~45 seconds without `--atoms`; several minutes with `--atoms`).

The [wrapper](checks/frankl_replay.py) pins the exact SHA-256 of [verify_new_bound.py](checks/verify_new_bound.py) (`9b86eb4f94f1cb28de2f9844e8c03117b36edb4495cd44cde7d58e058a95f88a`), recomputes all exact rational parameters and the signed clock sum, requires rejection of the target increased by $10^{-7}$ (`ArithmeticError: target too high`), passes `--target 11233338447/27789284894` explicitly to the verifier, and checks all 8 table minima, the tail endpoint ratio, the clock margin, and (by default) all 46 upstream ten-atom groups totalling 46,841,663 pairs.

The numerical output ends with:

```text
PASS 11233338447/27789284894
Numerical replay matched the claim, parameters, clock sum, and table minima.
```

Compare against [the recorded numerical output](checks/expected.txt). All acceptance checks use exact rational (`Fraction`) or scaled integer arithmetic with zero floating-point acceptance.

## Lean 4.36.0 replay (supporting lemmas)

From the repository root, use the [pinned toolchain](../../formal/lean-toolchain) and the repository’s Mathlib dependency:

```sh
(cd formal && lake exe cache get)
python3 -B conjectures/frankl-union-closed/lean/check.py formal
```

The [replay script](lean/check.py) verifies the pinned `Scope.lean` SHA-256 (`3310a65ca192ab9373b02be8554265c8bc43754c5faf0dee0b9228e41b7a5431`), compiles with `-DwarningAsError=true -DautoImplicit=false`, checks that only `{propext, Classical.choice, Quot.sound}` appear in `#print axioms`, forbids `sorry`/`admit`/`native_decide`, and replays `Scope`, `FranklCycle03`, and `Audit` independently with `leanchecker -v`. Compare with [the recorded replay](lean/expected.txt).

| Statement in [Scope.lean](lean/Scope.lean) | What is checked |
| --- | --- |
| `CurvatureRecoveryStatement` | Tangent convexity in $v$ and decrease in $y$ of $v(1-y)/(1-vy)$, plus conservativeness of the smaller incident node weight and upper entropy enclosure |
| `ThreePiecePlaneStatement` | Exact zero-exchange Gibbs/KL lower bound $-g J_2(a,b) + Lb \ge g a \ln(1-z)$ and boundary bound $-g J_2(1-v,\beta) + L\beta \ge -g h(v) + (-g\ln z)v$ for $0 < \beta \le v \le z < 1$ |
| `TailEndpointStatement` | Exact endpoint recovery of $F(l), F(h)$, concave extension of $F(z) > \alpha z^2$ on $[l, h]$, and the upgraded §9.2 small-end quadratic charge $N_1 = 1.515 + \alpha$ |
| `GroupedPriceEnvelopeStatement` | Linear price envelope $M_0 + L_1 u_{\text{ord}}$ across posterior bands and jumps |
| `SignedClockAndTransferStatement` | Signed clock summation (permitting negative $R_1, R_6, R_7$), exact clock shift/transfer identities, and global dilution transfer |
| `ExactCycle03BoundStatement` | Exact rational identities for $b = 11233338447/27789284894$, $\delta$, $\nu$, gain over Cycle 02, and strict inequalities above Cycle 02, Long, Shao–Zhou, and $0.404232728$ |

The [audit module](lean/Audit.lean) assembles all six statements. The reduction of arbitrary finite union-closed families to the aggregate entropy inequalities, the upstream analysis of Shao–Zhou §§2–9 and Long, and the finite rational certificates remain outside this Lean proof.
