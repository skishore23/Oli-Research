# Rota's Basis Conjecture for finite co-paving matroids with disjoint bases

## Worked example

Consider the 16-element ground set $E = \{0, 1, \dots, 15\}$ partitioned into four pairwise disjoint 4-element sets:

$$B_0 = \{0,1,2,3\}, \quad B_1 = \{4,5,6,7\}, \quad B_2 = \{8,9,10,11\}, \quad B_3 = \{12,13,14,15\}.$$

Let $M$ be the rank-$4$ matroid on $E$ whose circuits of size at most $4$ are

$$C_0 = \{0,4,8\}, \quad C_1 = \{1,5,10,15\}, \quad C_2 = \{1,6,9,15\}, \quad C_3 = \{2,5,9,15\}, \quad C_4 = \{2,6,10,15\}.$$

Any two distinct circuits among $C_0, \dots, C_4$ have union of size at least $6 = n + 2$, so every hyperplane of $M$ has cardinality at most $4$ and the dual matroid $M^*$ is paving of rank $12$ — that is, $M$ is **co-paving**. Yet $M$ lies outside the structural classes resolved without computer search (rank $4$ itself is settled computationally by Cheung, 2012, and Kirchweger–Scheucher–Szeider, 2022; this rank-$4$ example is illustrative, and the theorem's new content begins at higher ranks):

- **$M$ is not paving:** $C_0 = \{0,4,8\}$ is a circuit of size $3 < 4$, so $M$ has girth $3$ and is not covered by Geelen and Humphries (2006).
- **$M$ is not strongly base-orderable:** contracting element $15$ and restricting to $\{1,2,5,6,9,10\}$ yields the graphic matroid $M(K_4)$ (16 bases), so $M$ is not covered by Wild (1994).
- **Small-corank and high-girth asymptotic bounds do not apply:** $M$ has corank $12 = n(n-1)$ and girth $3 < n$.

Each $B_i$ avoids $C_0, \dots, C_4$ and is a basis of $M$. Among the $4^4 = 256$ rainbow 4-tuples in $B_0 \times B_1 \times B_2 \times B_3$, only $4$ contain $C_0$ and $4$ equal $C_1, \dots, C_4$, leaving $8 < 4^3 = 64$ dependent transversals. In a uniformly random row-permutation arrangement of $(B_0, B_1, B_2, B_3)$, the expected number of dependent columns is $8 / 64 = 1/8 < 1$, so there exists a $4 \times 4$ arrangement whose rows are $B_0, B_1, B_2, B_3$ and whose four columns are pairwise disjoint bases of $M$.

This construction extends directly to every rank $n \ge 4$ on $n^2$ elements partitioned into $n$ pairwise disjoint $n$-sets $B_0, \dots, B_{n-1}$: pick an $(n - 3)$-element rainbow set $Z$ using one element from each of $B_3, \dots, B_{n-1}$, pick six elements across $B_0, B_1, B_2$ supporting the four triangles $T_1, T_2, T_3, T_4$ of $M(K_4)$ (two elements from each of $B_0, B_1, B_2$), and pick a disjoint rainbow $3$-set $C_0$ using one unused element from each of $B_0, B_1, B_2$. Defining the circuits of size $\le n$ to be $C_0$ and $T_k \cup Z$ ($k = 1, 2, 3, 4$) gives pairwise unions of size $n + 2$ (between $T_a \cup Z$ and $T_b \cup Z$) or $n + 3$ (with $C_0$), yielding a finite co-paving matroid of rank $n$ with $n$ pairwise disjoint bases that is neither paving (girth $3 < n$) nor strongly base-orderable (contracting $Z$ gives an $M(K_4)$ minor).

## Theorem

**Rota's Basis Conjecture for finite co-paving matroids (pairwise disjoint bases).** Let $M$ be a finite co-paving matroid of rank $n \in \mathbb{N}$ (meaning every cocircuit of $M$ has cardinality at least $r(M^*)$, i.e. $M^*$ is paving). For any $n$ pairwise disjoint bases $B_0, \dots, B_{n-1}$ of $M$, there exists an $n \times n$ array $A : \mathrm{Fin}\, n \to \mathrm{Fin}\, n \to \alpha$ such that:

1. each row $i$ is a bijection $\mathrm{Fin}\, n \to B_i$ (`Function.Injective (A i)` and `Set.range (A i) = B i`), and
2. each column $j$ (`Set.range (fun i => A i j)`) is a basis of $M$.

Because $B_0, \dots, B_{n-1}$ are pairwise disjoint and each row is injective, the $n$ columns are automatically pairwise disjoint transversal bases partitioning $\bigcup_{i} B_i$.

## Proof summary

The Lean formalization ([Spec.lean](../../formal/Publication/RotaCopaving/Spec.lean) and [Proof.lean](../../formal/Publication/RotaCopaving/Proof.lean)) proceeds in four self-contained steps with no computer search or external case split:

1. **Dual-paving nullity bound.** For any non-spanning set $X \subseteq E(M)$, extend a basis $I$ of $X$ to a basis $B_0$ of $M$ and pick $e \in B_0 \setminus I$. The fundamental cocircuit $K = C^*(e, B_0)$ is disjoint from $H = \operatorname{cl}_M(B_0 \setminus \{e\})$, and co-paving gives $|K| \ge r(M^*) = |E(M)| - n$, forcing $|H| \le n$. Since $X$ and $(B_0 \setminus \{e\}) \setminus I$ are disjoint subsets of $H$, $|X| \le r_M(X) + 1$. Consequently, any two distinct circuits $C_1 \ne C_2$ of $M$ satisfy $|C_1 \cup C_2| \ge r_M(C_1 \cup C_2) + 2$ and hence cannot be non-spanning, yielding $|C_1 \cup C_2| \ge n + 2$.
2. **Fiber partition and Hamming-cube double-counting ($n \ge 2$).** Fixing bijections $e_i : \mathrm{Fin}\, n \to B_i$, let $\mathrm{Bad} \subseteq (\mathrm{Fin}\, n \to \mathrm{Fin}\, n)$ be the set of dependent rainbow tuples. Projecting out any coordinate $i_0$ partitions $H = (\{i \ne i_0\} \to \mathrm{Fin}\, n)$ into full-bad fibers $R$ (tuples already containing a circuit), single-bad fibers $Y$, and empty fibers $G$, using $|C_1 \cup C_2| \ge n + 2$ to rule out two distinct bad extensions in any non-$R$ fiber. Double-counting Hamming-distance-$1$ edges between $R$ and $G$ shows every $y \in R$ has at least $2(n - 1)$ neighbors in $G$ (since every circuit inside a basis union has size $\ge 2$) while every $y' \in G$ has at most $1$ neighbor in $R$. Hence $|G| \ge 2(n - 1)|R|$ and
   $$|\mathrm{Bad}| + (n - 1)|R| \le n^{n - 1}.$$
3. **Exact first-moment identity.** Over the space $\Omega = (\mathrm{Fin}\, n \to \mathrm{Equiv.Perm}\, (\mathrm{Fin}\, n))$ of all $(n!)^n$ row-permutation arrays, let $X(\sigma)$ count the dependent columns of $\sigma$. Symmetry of permutations fixing one entry yields the exact integer identity
   $$n^{n - 1} \sum_{\sigma \in \Omega} X(\sigma) = |\mathrm{Bad}| \cdot |\Omega|.$$
4. **Closure (including the equality case).** If $|\mathrm{Bad}| < n^{n - 1}$, then $\sum_\sigma X(\sigma) < |\Omega|$ and some $\sigma \in \Omega$ has $X(\sigma) = 0$. If $|\mathrm{Bad}| = n^{n - 1}$, then $R = \emptyset$ on every coordinate, so any two distinct tuples in $\mathrm{Bad}$ differ in at least two coordinates. Fixing $t_1 \in \mathrm{Bad}$, at most $1 + n(n^{n - 2} - 1) = n^{n - 1} - (n - 1) < |\mathrm{Bad}|$ bad tuples agree with $t_1$ in any coordinate, yielding $t_2 \in \mathrm{Bad}$ disjoint from $t_1$. Placing $t_1, t_2$ in columns $0, 1$ exhibits $\sigma_0 \in \Omega$ with $X(\sigma_0) \ge 2$, forcing some $\sigma \in \Omega$ to have $X(\sigma) = 0$.

## Scope, attribution, and limitations

- **Disjoint bases only.** Like Geelen and Humphries (2006) for paving matroids, this theorem assumes the $n$ input bases $B_0, \dots, B_{n-1}$ are pairwise disjoint. Rota's Basis Conjecture in general allows overlapping bases, and the standard reduction via parallel copies does not preserve the co-paving property (two parallel pairs already have nullity $2$ in a non-spanning set for $n \ge 3$). The overlapping-bases case for co-paving matroids remains open.
- **Prior art and positioning.** Rota's Basis Conjecture was posed by Rota (1989) and published in Huang and Rota (1994). Prior resolved classes include strongly base-orderable matroids (Wild, 1994), rank $\le 3$ (Chan, 1995), paving matroids with disjoint bases (Geelen and Humphries, 2006, *SIAM J. Discrete Math.* 20(4):1042–1045), rank $4$ (Cheung, 2012; Kirchweger, Scheucher, and Szeider, 2022), asymptotic packings/coverings (Pokrovskiy, 2020; Montgomery and Sauermann, 2025, `arXiv:2508.05601`), small-corank partial packings of $n - k^3$ rainbow bases (McGuinness, 2021, `arXiv:2107.07024`), asymptotic packings for matroids of girth $\ge n - o(\sqrt{n})$ with no element in more than $o(\sqrt{n})$ of the bases (Friedman and McGuinness, 2023, `arXiv:1908.01216`), and characteristic-$p$ / Alon–Tarsi regular matroid families (Ercan, 2026, `arXiv:2612.11136`, `arXiv:2612.11180`). The present theorem addresses the exact dual class to Geelen–Humphries (2006) in the disjoint-bases setting using a finite subcube-packing and first-moment argument. Priority rests on our literature search, which located no prior proof covering all co-paving matroids with disjoint bases; pointers to earlier work are welcome.
- **Note on strength.** In fact, the combinatorial core requires only that $M$ is finite co-paving of rank $n$ and that $B_0, \dots, B_{n-1}$ are pairwise disjoint $n$-element subsets containing no loops of $M$; the public claim states the standard Rota Basis Conjecture hypothesis (`∀ i, M.IsBase (B i)`).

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
