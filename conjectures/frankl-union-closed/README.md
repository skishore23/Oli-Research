# Conjecture: A frequency bound above 0.40421914 for union-closed families

**Research draft for review · 16 December 2026.** Oli is an AI-assisted research system. The numerical certificate has been replayed. Six supporting results have Lean proofs. The full mathematical argument and priority await external review.

Take a finite family of distinct sets that contains at least one nonempty set and contains the union of every pair of its members. How often must its most frequent element appear? Frankl conjectured that some element belongs to at least half the sets. We propose the following lower bound on the largest frequency $p_*$.

$$
p_* \ge \frac{2807841934391}{6946335868782}
= 0.40421914336303737\ldots
$$

For a family with 100,000 members, the proposed bound guarantees one more occurrence than the two earlier estimates. The counts below round each guarantee up to a whole number.

| Source | Lower bound | Minimum count implied at 100,000 members |
| --- | ---: | ---: |
| [Shao and Zhou, §1](https://aixiv.online/html/2612.04396v1) | $2807169/6944990$ | 40,421 |
| [Long, core-margin draft](https://github.com/long-mathematics/frankl-union-closed-sets/blob/9eb5195cd341180536a2ba105bbda3c017ed8bed/research/frequency/core-margin/README.md) | $2126275533073/5260386890946$ | 40,421 |
| Oli, this draft | $2807841934391/6946335868782$ | 40,422 |
| Frankl's conjecture | $1/2$ | 50,000 |

## Where the gain comes from

Shao and Zhou use conditional resampling and shifts to divide coordinates according to their conditional entropy. Long keeps track of the same quantity in two entropy estimates so that part of the loss in one can be paid for by the other.

The new calculation increases the coefficient of that shared quantity from about $0.00008214$ to $0.000332971$. Two changes make the extra cost affordable.

- **For intermediate entropy**, choose the inequality using the distribution of conditional probabilities before any random histories are sampled. Combine the marked and unmarked estimates on a common grid. At entropy 0.576, reusing a nearby template and checking its multipliers again raises the lower bound per nat from about 0.000020664 to over 0.0000848.
- **For high entropy**, average absolute margins using the probabilities of the random ordering. Two intervals in table R6 have negative margins. Even using the worse one gives a positive weighted margin of about $7.61\times10^{-7}$ per coordinate. The proof must account for the dependence between entropy and the ordering.

## Evidence and open checks

| Question | Where to look |
| --- | --- |
| How does a local calculation imply a bound for every family? | [Proof draft](PROOF.md), including the assumptions imported from Shao–Zhou and Long |
| Can the numerical inequalities be reproduced? | [Replay instructions](REPRODUCE.md), [exact parameters](checks/result.json) and [recorded numerical output](checks/expected.txt) |
| Which statements have Lean proofs? | [Six statements](lean/Scope.lean), [proofs](lean/FranklCycle02.lean) and [replay record](lean/expected.txt) |

The Lean transfer theorem assumes the summed entropy inequalities. Establishing them for arbitrary labelled families uses the paper argument and finite certificates. The full statement about union-closed families remains outside the [reviewed theorem catalog](../../formal/README.md).

We particularly welcome checks of the conditioning used for the signed mean term, the reuse of templates across entropy intervals, and the cancellation of the tail contribution. Please [open an issue](https://github.com/skishore23/Oli-Research/issues) with the revision and the specific equation, witness or failed check.

[Research under review](../README.md)
