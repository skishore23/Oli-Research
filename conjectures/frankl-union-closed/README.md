# Conjecture: A frequency bound above 0.40423272 for union-closed families

**Research draft for review · 16 December 2026.** Oli is an AI-assisted research system. The numerical certificate has been replayed with zero floating-point acceptance, including all 46,841,663 upstream ten-atom template pairs. Six supporting analytic and rational lemmas have pure-kernel Lean 4.36.0 proofs. The full mathematical argument and priority await independent specialist review.

Take a finite family of distinct sets that contains at least one nonempty set and contains the union of every pair of its members. How often must its most frequent element appear? Frankl conjectured that some element belongs to at least half the sets. We propose the following lower bound on the largest frequency $p_*$, superseding Oli’s earlier Cycle 02 draft (`0.40421914336`, preserved at commit `1b3a30a`).

$$
p_* \ge \frac{11233338447}{27789284894}
= 0.4042327281845743\ldots
$$

| Source | Lower bound | Decimal | Gain above `0.4042` |
| --- | ---: | ---: | ---: |
| [Shao and Zhou, §1](https://aixiv.online/html/2612.04396v1) | $2807169/6944990$ | `0.40420058201` | `+5.820 × 10⁻⁷` |
| [Long, core-margin draft](https://github.com/long-mathematics/frankl-union-closed-sets/blob/9eb5195cd341180536a2ba105bbda3c017ed8bed/research/frequency/core-margin/README.md) | $2126275533073/5260386890946$ | `0.40420516155` | `+5.162 × 10⁻⁶` |
| Oli, earlier Cycle 02 draft (`1b3a30a`) | $2807841934391/6946335868782$ | `0.40421914336` | `+1.914 × 10⁻⁵` |
| **Oli, Cycle 03 (this draft)** | **$11233338447/27789284894$** | **`0.40423272818`** | **`+3.273 × 10⁻⁵`** |
| Frankl’s conjecture | $1/2$ | `0.50000000000` | — |

## Where the gain comes from

Shao and Zhou use conditional resampling and shifts to partition coordinates by conditional entropy. Long tracks a shared tail moment across two entropy estimates so surplus in the tail pays for a sharper global bound. This Cycle 03 calculation lifts the shared moment weight $\alpha$ from $0.00008214$ (Long) and $0.000332971$ (Cycle 02) to **$\alpha = 0.00057675$** (`7.02×` Long’s $\alpha$) without modifying the 46.8 million ten-atom inequalities:

- **Exact tail endpoint reserve and small-end upgrade:** Evaluates Shao–Zhou’s concave quadratic margin $F(z) > \alpha z^2$ directly at both endpoints of all 637 moment bands (limiting at band 535, `0.00063547 > α`) and absorbs $\alpha$ into the small-end quadratic charge $N = 1.515 + \alpha$.
- **Curvature recovery in posterior rounding:** Proves $\partial_{yy} h(vy) / h''(y) = v(1-y)/(1-vy)$ is convex in $v$ and decreasing in $y$ in the zero-exchange region (`lo ≥ 0.28`), tightening the node entropy rounding charge from $r H$ to $r H - \min(r, w)\max(0, H - E)$ with $w = s(1-x_{i+1})/(1-sx_{i+1})$.
- **Sharpened three-piece planes, lower pairing weight and cutoff:** Lowers the pairing weight to $\lambda = 0.3080826$ and the survivor deletion cutoff to $0.5775$, introduces certified three-piece zero-exchange supporting planes with band-dependent Jensen multipliers (`0.315`, `0.445`, `0.4`), and re-optimizes all 299 entropy strips / 706 posterior band-groups with three scalar moment floors (`0.968`, `0.9666`, `0.964024`).
- **Signed clock summation:** Integrates absolute residuals over the random clock weights (`0.80` `R1`, `0.05` `R2/R3`, `0.05` `R4/R5`, `0.10` `R6/R7`), absorbing negative residuals in `R1`, `R6`, and `R7` with a strictly positive net clock margin (`clock × 20 ≈ +1.100 × 10⁻⁶`).

## Evidence and open checks

| Question | Where to look |
| --- | --- |
| How does the full argument work and what should reviewers check? | [Manuscript and proof draft](PROOF.md), including seven explicit audit questions for specialists |
| Can the exact rational certificate be reproduced? | [Replay instructions](REPRODUCE.md), [exact parameters](checks/result.json), [replay wrapper](checks/frankl_replay.py), and [recorded output](checks/expected.txt) |
| Which supporting statements have pure-kernel Lean 4 proofs? | [Six statements](lean/Scope.lean), [proofs](lean/FranklCycle03.lean), and [replay record](lean/expected.txt) |

The Lean modules prove six supporting analytic reduction and exact rational arithmetic lemmas (`REPLAY_OK 4.36.0`). Establishing the aggregate entropy inequalities for arbitrary labelled union-closed families relies on the paper argument (importing Shao–Zhou §§2–9 and Long’s labelled reduction) and the finite exact-rational certificate. The full end-to-end statement over arbitrary union-closed families remains outside the [reviewed theorem catalog](../../formal/README.md).

We particularly welcome independent specialist review of the seven points listed in [PROOF.md §6](PROOF.md#6-specific-audit-questions-for-specialist-reviewers) (curvature recovery in rounding, three-piece zero-exchange planes, lower pairing weight and cutoff isolation, tail endpoint and small-end upgrade, signed mean multipliers, cross-strip template transfer, and signed clock summation). Please [open an issue](https://github.com/skishore23/Oli-Research/issues) with the revision and the specific equation, witness, or failed check.

[Research under review](../README.md)
