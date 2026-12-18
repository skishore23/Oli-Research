# Exact one-dimensional transport for equal-weight rational clouds

Take three particles at `[2, 0, 0]` and three at `[0, 1, 1]`. Each
particle carries a third of the mass. Matching in input order costs
$(2+1+1)/3=4/3$. Sorting both lists pairs $0$ with $0$, $0$ with $1$,
and $2$ with $1$. The cost is **2/3**. Splitting particles between
destinations cannot improve it. Discarding duplicates would change the
problem.

Oli Project formalized this part of the [LeanMFG roadmap](https://github.com/Varifold-Lab/LeanMFG/blob/682517952b8fb92d488543baec7fb6dbbd6e0598/plans/chapter-3-computational-mfg.md#L126-L141)
for [issue 9](https://github.com/Varifold-Lab/LeanMFG/issues/9). Oli is
an AI-assisted research system. The [sorting formula](https://www.gpeyre.com/ot4ml/myst/_build/html/matching/)
is classical. See also TauCeti's [general monotone coupling theorem](https://github.com/TauCetiProject/TauCeti/blob/ee9a02b7a01f6109b956246654c114c3b071e632/TauCeti/MeasureTheory/OptimalTransport/Wasserstein/Rearrangement.lean).
This standalone contribution uses Mathlib directly.

## What you can reuse

* [CloudTransport.distance](Scope.lean) takes two functions from
  `Fin (n+1)` to ℚ. The type excludes empty and unequal sizes.
  The executable returns the exact mean absolute gap after sorting.
* [CloudTransport.result](Proof.lean) identifies its real value with the
  **attained minimum** over nonnegative real matrices on the original
  indices with every row and column sum equal to $1/(n+1)$. It also
  proves invariance under independent permutations of the inputs.
* [CloudTransport.potential](Proof.lean) works directly with two monotone
  real-valued functions on a linearly ordered index type and any finite
  set of indices. It gives a single 1-Lipschitz function $f$ satisfying
  $f(x_i)-f(y_i)=|x_i-y_i|$ on each selected pair.

To see why this works, add pairs from largest to smallest index.
For $a≤b$, replace $f(t)$ by $\max(f(t), f(b)+b-t)$. This keeps the
function 1-Lipschitz and fixes every previous right endpoint because
each is at least $b$. The previous left values can only increase, and
the Lipschitz bound prevents any tight pair from improving. For $a>b$
swap the roles and negate the function. Summing the resulting inequality
against a plan uses both marginals. Matching equal ranks attains equality.

The [controls](Audit.lean) include a genuine split plan for `[0,0]` and
`[0,2]`. Every entry is $1/4$ and the cost is 1. Sending both rows
entirely to zero costs zero but fails the column condition. Six
executable checks cover ties, permutations, translation and a singleton.

This covers finite matrices for the line metric. The connections to
probability measures, differing weights, floating-point error and the
rest of the LeanMFG milestone remain separate. This contribution is
outside the reviewed theorem catalog.

## Replay

Use Git, Bash, Elan and `shasum`. From this directory with a fresh
Mathlib checkout, match the [upstream dependency pin](https://github.com/Varifold-Lab/LeanMFG/blob/682517952b8fb92d488543baec7fb6dbbd6e0598/lakefile.toml).

```sh
lib=$(mktemp -d)
git -C "$lib" init -q
git -C "$lib" remote add origin https://github.com/leanprover-community/mathlib4.git
git -C "$lib" fetch --depth=1 origin 5ed2965256430c3649e86755f9576b54eca72435
git -C "$lib" checkout --detach FETCH_HEAD
(cd "$lib" && lake exe cache get Mathlib/Basic/Real/Basic.lean \
  Mathlib/Data/Fin/Tuple/Sort.lean Mathlib/Data/Finset/Max.lean \
  Mathlib/Algebra/BigOperators/Ring/Finset.lean Mathlib/Data/Rat/BigOperators.lean \
  Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Tactic/Linarith.lean \
  Mathlib/Tactic/Positivity.lean Mathlib/Algebra/BigOperators/Fin.lean \
  Mathlib/Data/Fin/VecNotation.lean Mathlib/Tactic/NormNum.lean)
bash check.sh "$lib"
```

The [script](check.sh) checks the specification hash, compiles with
warnings fatal, inspects nine axiom reports and replays three modules
in separate kernel processes. The [recorded run](replay.txt) used
Lean 4.34.0 on Apple silicon. The platform line varies by host.
