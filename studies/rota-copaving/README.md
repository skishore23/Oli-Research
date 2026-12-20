# Rota's Basis Conjecture for finite co-paving matroids with disjoint bases

**Correction, December 20, 2026.** Yan-cheng Lin's [Theorem 1.2](#prior-work-and-correction)
already covers this case, including inputs with repeated or overlapping bases.
We withdraw the [original priority and open-status statements](https://github.com/skishore23/Oli-Research/blob/d70fd590ef4374e1e02c731e93f07289471c239f/studies/rota-copaving/README.md#scope-attribution-and-limitations).
Oli Project gives a different counting proof for disjoint bases.
The Lean statement and proof are unchanged.

## Worked example

Consider the 16-element ground set $E = \{0, 1, \dots, 15\}$ partitioned into four pairwise disjoint 4-element sets:

$$B_0 = \{0,1,2,3\}, \quad B_1 = \{4,5,6,7\}, \quad B_2 = \{8,9,10,11\}, \quad B_3 = \{12,13,14,15\}.$$

Let $M$ be the rank-$4$ matroid on $E$ whose circuits of size at most $4$ are

$$C_0 = \{0,4,8\}, \quad C_1 = \{1,5,10,15\}, \quad C_2 = \{1,6,9,15\}, \quad C_3 = \{2,5,9,15\}, \quad C_4 = \{2,6,10,15\}.$$

Any two distinct circuits among $C_0, \dots, C_4$ have union of size at least $6 = n + 2$, so every hyperplane of $M$ has cardinality at most $4$ and the dual matroid $M^*$ is paving of rank $12$ — that is, $M$ is **co-paving**. The three-element circuit $C_0$ shows why the paving and co-paving
hypotheses differ. The matroid itself is not paving because its rank is four.

Each $B_i$ avoids $C_0, \dots, C_4$ and is a basis of $M$. Among the $4^4 = 256$ rainbow 4-tuples in $B_0 \times B_1 \times B_2 \times B_3$, only $4$ contain $C_0$ and $4$ equal $C_1, \dots, C_4$, leaving $8 < 4^3 = 64$ dependent transversals. In a uniformly random row-permutation arrangement of $(B_0, B_1, B_2, B_3)$, the expected number of dependent columns is $8 / 64 = 1/8 < 1$, so there exists a $4 \times 4$ arrangement whose rows are $B_0, B_1, B_2, B_3$ and whose four columns are pairwise disjoint bases of $M$.

## Theorem

**Rota's Basis Conjecture for finite co-paving matroids (pairwise disjoint bases).** Let $M$ be a finite co-paving matroid of rank $n \in \mathbb{N}$ (meaning every cocircuit of $M$ has cardinality at least $r(M^*)$, i.e. $M^*$ is paving). For any $n$ pairwise disjoint bases $B_0, \dots, B_{n-1}$ of $M$, there exists an $n \times n$ array $A : \mathrm{Fin}\, n \to \mathrm{Fin}\, n \to \alpha$ such that:

1. each row $i$ is a bijection $\mathrm{Fin}\, n \to B_i$ (`Function.Injective (A i)` and `Set.range (A i) = B i`), and
2. each column $j$ (`Set.range (fun i => A i j)`) is a basis of $M$.

Because $B_0, \dots, B_{n-1}$ are pairwise disjoint and each row is injective, the $n$ columns are automatically pairwise disjoint transversal bases partitioning $\bigcup_{i} B_i$.

## Proof summary

The Lean formalization ([Spec.lean](../../formal/Publication/RotaCopaving/Spec.lean) and [Proof.lean](../../formal/Publication/RotaCopaving/Proof.lean)) handles ranks zero and one directly. For $n \ge 2$ it uses four steps.

1. **Dual-paving nullity bound.** For any non-spanning set $X \subseteq E(M)$, extend a basis $I$ of $X$ to a basis $B_0$ of $M$ and pick $e \in B_0 \setminus I$. The fundamental cocircuit $K = C^*(e, B_0)$ is disjoint from $H = \operatorname{cl}_M(B_0 \setminus \{e\})$, and co-paving gives $|K| \ge r(M^*) = |E(M)| - n$, forcing $|H| \le n$. Since $X$ and $(B_0 \setminus \{e\}) \setminus I$ are disjoint subsets of $H$, $|X| \le r_M(X) + 1$. Consequently, any two distinct circuits $C_1 \ne C_2$ of $M$ satisfy $|C_1 \cup C_2| \ge r_M(C_1 \cup C_2) + 2$ and hence cannot be non-spanning, yielding $|C_1 \cup C_2| \ge n + 2$.
2. **Fiber partition and Hamming-cube double-counting ($n \ge 2$).** Fixing bijections $e_i : \mathrm{Fin}\, n \to B_i$, let $\mathrm{Bad} \subseteq (\mathrm{Fin}\, n \to \mathrm{Fin}\, n)$ be the set of dependent rainbow tuples. Projecting out any coordinate $i_0$ partitions $H = (\{i \ne i_0\} \to \mathrm{Fin}\, n)$ into full-bad fibers $R$ (tuples already containing a circuit), single-bad fibers $Y$, and empty fibers $G$, using $|C_1 \cup C_2| \ge n + 2$ to rule out two distinct bad extensions in any non-$R$ fiber. Double-counting Hamming-distance-$1$ edges between $R$ and $G$ shows every $y \in R$ has at least $2(n - 1)$ neighbors in $G$ (since every circuit inside a basis union has size $\ge 2$) while every $y' \in G$ has at most $1$ neighbor in $R$. Hence $|G| \ge 2(n - 1)|R|$ and
   $$|\mathrm{Bad}| + (n - 1)|R| \le n^{n - 1}.$$
3. **Exact first-moment identity.** Over the space $\Omega = (\mathrm{Fin}\, n \to \mathrm{Equiv.Perm}\, (\mathrm{Fin}\, n))$ of all $(n!)^n$ row-permutation arrays, let $X(\sigma)$ count the dependent columns of $\sigma$. Symmetry of permutations fixing one entry yields the exact integer identity
   $$n^{n - 1} \sum_{\sigma \in \Omega} X(\sigma) = |\mathrm{Bad}| \cdot |\Omega|.$$
4. **Closure (including the equality case).** If $|\mathrm{Bad}| < n^{n - 1}$, then $\sum_\sigma X(\sigma) < |\Omega|$ and some $\sigma \in \Omega$ has $X(\sigma) = 0$. If $|\mathrm{Bad}| = n^{n - 1}$, then $R = \emptyset$ on every coordinate, so any two distinct tuples in $\mathrm{Bad}$ differ in at least two coordinates. Fixing $t_1 \in \mathrm{Bad}$, at most $1 + n(n^{n - 2} - 1) = n^{n - 1} - (n - 1) < |\mathrm{Bad}|$ bad tuples agree with $t_1$ in any coordinate, yielding $t_2 \in \mathrm{Bad}$ disjoint from $t_1$. Placing $t_1, t_2$ in columns $0, 1$ exhibits $\sigma_0 \in \Omega$ with $X(\sigma_0) \ge 2$, forcing some $\sigma \in \Omega$ to have $X(\sigma) = 0$.

## Prior work and correction

Yan-cheng Lin, [*Rainbow decompositions of disjoint bases in split matroids and repeated bases in paving matroids*](https://hexagonmath.org/pdf/2612.01857v1#page=1),
paper 04 in [*Rota's Basis Conjecture and Related Problems*](https://doi.org/10.5281/zenodo.25160497),
appeared before our December 19 release. Theorem 1.2 allows $m$ bases
in rank $r$ with $m \ge r$, including repetitions. It suffices that the
simplification of the restriction to the elements used, or its dual, is paving.

**Why this includes our case.** Set $m=r=n$. Restriction and simplification
here just delete elements, so on the dual side we contract a set $D$.
If a paving matroid has rank $s$ and $D$ has rank $d$, a set of fewer
than $s-d$ remaining elements together with a basis of $D$ has size
less than $s$. It is independent, so the remaining set is independent
after contraction. Thus the dual is still paving.

Lin's [`repeated_rows`](https://github.com/lin522026298/rota-basis-papers/blob/a395e26e88d564bdc6d3b393c075e8a622f42ccc/lean/RotaSeries/P04/RowBases.lean#L30-L40)
also allows the identity representative map on the elements used.
Each column of the [layout](https://github.com/lin522026298/rota-basis-papers/blob/a395e26e88d564bdc6d3b393c075e8a622f42ccc/lean/RotaSeries/P04/Basic.lean#L10-L15)
then has $n$ distinct row labels, hence one entry from each row.
Since the columns partition all labelled occurrences, reading across
row $i$ lists each member of $B_i$ exactly once. The column elements
form a basis by Lin's conclusion. At rank zero the array is empty.

This comparison uses the paper and the pinned Lean declarations.
We did not rebuild Lin's project. Our proof counts dependent transversals
and handles equality in the averaging bound. It assumes pairwise disjoint
input bases throughout the counting argument. Neither result settles
Rota's conjecture for all matroids.

## Reproducing the Lean verification

From the `formal/` directory with Lean `4.36.0` on `PATH`:

```bash
lake build Publication.RotaCopaving.Proof
lake env leanchecker -v Publication.RotaCopaving.Spec
lake env leanchecker -v Publication.RotaCopaving.Proof
python3 -B check.py
python3 -B check_regressions.py
python3 -B ../.github/check_catalog.py
```

<!-- BEGIN LEAN CLAIM -->

## Lean-checked claim

```lean
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Dual
import Mathlib.Combinatorics.Matroid.Rank.ENat

namespace RotaCopaving

/-- A matroid `M` is paving if every circuit of `M` has cardinality at least `M.eRank`. -/
def IsPaving {α : Type*} (M : Matroid α) : Prop :=
  ∀ C, M.IsCircuit C → M.eRank ≤ C.encard

/-- A matroid `M` is co-paving if its dual matroid `M✶` is paving. -/
def IsCopaving {α : Type*} (M : Matroid α) : Prop :=
  IsPaving M✶

/-- Rota's Basis Conjecture for finite co-paving matroids with pairwise disjoint bases:
given any finite co-paving matroid `M` of rank `n` and `n` pairwise disjoint bases
`B 0, ..., B (n - 1)` of `M`, their elements can be arranged into an `n × n` array `A`
whose `i`-th row is a bijection `Fin n → B i` and whose every column is a basis of `M`. -/
def statement : Prop :=
  ∀ (α : Type) (n : ℕ) (M : Matroid α) [M.Finite],
    IsCopaving M →
    M.eRank = (n : ℕ∞) →
    ∀ B : Fin n → Set α,
      (∀ i, M.IsBase (B i)) →
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      ∃ A : Fin n → Fin n → α,
        (∀ i, Function.Injective (A i) ∧ Set.range (A i) = B i) ∧
        (∀ j, M.IsBase (Set.range (fun i => A i j)))

end RotaCopaving
```

[Independent scope and significance review](../../formal/reviews/rota-copaving.json)

<!-- END LEAN CLAIM -->
