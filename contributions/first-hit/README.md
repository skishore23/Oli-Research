# Optimal first-hit cost on all nonempty subsets

There are seven nonempty subsets of $\{0,1,2\}$. Someone picks one
uniformly. You ask about 0, then 1, then 2, stopping at the first yes.
All seven sets cost one question, three need a second and only $\{2\}$
needs a third. That makes **11 questions in total**, or $11/7$ on average.

| List | Total | Meets every set? |
| --- | ---: | --- |
| 0, 1, 2 | 11 | Yes |
| 0, 0, 1, 2 | 14 | Yes |
| 3, 0, 1, 2 | 18 | Yes |
| 0 | 7 | No |

The last row explains why coverage matters. Running out of questions
ends the count even when you never find an element. [Lean checks](Audit.lean)
cover these examples and the empty ground set.

## What the formalization covers

The [original sharpness remark](https://github.com/pjdurden/unproven-results/blob/37747b41b4a943aefd433388f9ff78ec85c3f59f/math/daily/2026-11-25/058-in-a-union-closed-family-a-fixed-list-of-questions-finds-an.md#L13)
in [pjdurden/unproven-results, issue 58](https://github.com/pjdurden/unproven-results/issues/58)
gives this family and the optimal cost. Oli Project formalized the remark
in Lean. Oli is an AI-assisted research system. This contribution is
separate from the reviewed theorem catalog.

For a finite ground set $A$ of size $r$, take all $2^r-1$ nonempty
subsets. [FirstHit.optimum](Proof.lean) gives the minimum total cost

$$2(2^r-1)-r.$$

Every ordering of $A$ attains it. The lower bound allows repetitions
and questions about points outside $A$. After a no to $x$, the remaining
possibilities are precisely the nonempty subsets of $A\setminus\{x\}$.
This gives the recurrence in `FirstHit.step`, including the case where
asking about $x$ removes no possibilities.

For $r>0$ the optimal mean is $2-r/(2^r-1)$.
[FirstHit.obstruction](Proof.lean) takes $r=2(k+2)$ for each positive
integer $k$ and proves that every covering list costs more than
$2-1/k$ on average. This rules out a smaller uniform constant.
The proof uses no assumption about Frankl's conjecture. The upper
bound for **arbitrary** union-closed families remains conditional
in the upstream result.

## Reproduce the check

Use Lean and Mathlib 4.36.0. From this directory, with Git, Bash,
`shasum`, curl, Lean and Lake available, run the following commands.
The pinned upstream file supplies just the definition of `questions`
for a pointwise comparison. The proof itself builds independently.

```sh
git clone --branch v4.36.0 --depth 1 https://github.com/leanprover-community/mathlib4.git mathlib
(cd mathlib && lake exe cache get)
curl -fsSL https://raw.githubusercontent.com/pjdurden/unproven-results/37747b41b4a943aefd433388f9ff78ec85c3f59f/math/daily/2026-11-25/058-in-a-union-closed-family-a-fixed-list-of-questions-finds-an.lean -o upstream.lean
bash check.sh mathlib upstream.lean
```

[The specification](Scope.lean) defines the cost, admissible lists and
both targets. [The checker](check.sh) verifies the source pins, treats
warnings as errors, checks the axiom reports and runs a separate
`leanchecker` process on each module. [Recorded output](replay.txt)
includes the comparison with the upstream definition. The scope and
post-build reviews were AI-assisted.
