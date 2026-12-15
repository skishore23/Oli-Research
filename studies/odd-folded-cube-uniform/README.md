# Dimension-uniform storage bounds on odd folded cubes

In the antipodal folded 11-cube ($k=5$), each vertex is represented by a subset of 10 coordinates and can recover its own symbol from its 10 one-bit neighbors together with its antipodal complement. An ordinary vertex cover costs 638 symbols. The overlapping majority-shadow construction selects 506 seed vertices and pays for 66 middle-layer centers to certify $h(V) \le 572$. The Lean-checked theorem below establishes this bound simultaneously for **every** odd folded cube of dimension $2k + 1$ ($k \ge 1$).

## Uniform bound and concrete values

Let $V_k = \mathrm{Finset}(\mathrm{Fin}(2k))$ ($|V_k| = 4^k$) be the antipodal quotient of the $(2k+1)$-cube, where $u, v \in V_k$ are adjacent iff $|u \setminus v| + |v \setminus u| = 1$ or $v = \mathrm{univ} \setminus u$. Write $s = \lfloor k/2 \rfloor$. For every normalized recoverable entropy function $h : \mathrm{Finset}(V_k) \to \mathbb R$ (`Valid`),

$$
2\,h(V_k) \le 4^k + \binom{2s}{s}\binom{2k-2s}{k-s}.
$$

| $k$ | Dimension $2k+1$ | Vertices $4^k$ | Ordinary vertex-cover bound | Certified bound $h(V_k) \le$ |
|---:|---:|---:|---:|---:|
| 1 | 3 | 4 | 3 | **3** |
| 2 | 5 | 16 | 11 | **10** |
| 3 | 7 | 64 | 42 | **38** |
| 4 | 9 | 256 | 163 | **146** |
| 5 | 11 | 1,024 | 638 | **572** |

Asymptotically, the excess over $4^k / 2$ scales as $(1 + o(1)) 4^k / (\pi k)$, improving the $\Theta(4^k / \sqrt{k})$ ordinary vertex-cover excess across every odd dimension. For $k=2,3,4$ this recovers the earlier individually checked bounds for the folded 5-, 7-, and 9-cubes ([folded 5-cube](../folded-cube-storage/README.md) · [recovery entropy certificates](../recovery-entropy-certificates/README.md)).

## Proof structure

1. **Complement involution:** Map each subset $u \subseteq \mathrm{Fin}(2k)$ to $p(u) = \mathrm{univ} \setminus u$. Since complement preserves both single-bit differences and antipodal pairs, averaging $h$ with its pullback under $p$ yields an involution-invariant valid polymatroid $g$ with $g(V_k) = h(V_k)$.
2. **Majority centers and shadow separation:** Fix a block of $2s$ coordinates and let $D$ be the middle $k$-sets with strictly more than $s$ elements in the block, with $E = p(D)$. Any two members of $D$ intersect in at least two coordinates of the block, which separates $D$ from $E$ and separates their lower shadows $D^-$ and $E^-$.
3. **Off-middle independent set:** Let $J$ select sets of weight $w > k$ with $w + k$ even and sets of weight $w < k$ with $w + k$ odd. One-bit flips change parity and complement swaps sides while preserving parity, so $J$ is an independent set picking exactly one vertex from each off-middle antipodal pair ($2|J| = 4^k - \binom{2k}{k}$).
4. **Three parallel recoveries and exact tie count:** With $P = D \cup E \cup D^- \cup E^-$, $Q = D \cup D^+ \cup E^-$, $A = V_k \setminus P$, $B = V_k \setminus Q$, $S = V_k \setminus (J \cup D \cup E)$, and $T = D$, the sets satisfy $S \leadsto A$, $A \cup B \leadsto V_k$, and $(A \cap B) \cup T \leadsto p(B)$. The one-cross involution inequality yields $h(V_k) \le |S| + |T| = 4^k - |J| - |D|$. Splitting tied middle $k$-sets across the $2s$-block and its complement gives $2|D| = \binom{2k}{k} - \binom{2s}{s}\binom{2k-2s}{k-s}$, proving $2h(V_k) \le 4^k + \binom{2s}{s}\binom{2k-2s}{k-s}$.

## Scope and limitations

- The formal theorem certifies an upper bound on normalized recoverable entropy $h(V_k)$ for all odd folded cubes of dimension $2k + 1 \ge 3$. No matching storage code is asserted.
- The [odd folded-cube storage dossier](../../conjectures/odd-folded-cube-storage/README.md) retains the broader background, Barg–Zémor lower-bound comparisons, and scalar classification checkpoint.

<!-- BEGIN LEAN CLAIM -->

## Lean-checked claim

```lean
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic

namespace OddFoldedCubeUniform

/-- Normalized recoverable entropy on a finite neighborhood system:
empty set zero, unit singletons, monotonicity, submodularity, and exact local recovery. -/
def Valid {V : Type} [Fintype V] [DecidableEq V] (N : V → Finset V) (h : Finset V → ℝ) : Prop :=
  h ∅ = 0 ∧
  (∀ v, h {v} ≤ 1) ∧
  (∀ S T : Finset V, S ⊆ T → h S ≤ h T) ∧
  (∀ S T : Finset V, h (S ∪ T) + h (S ∩ T) ≤ h S + h T) ∧
  (∀ v, h (insert v (N v)) = h (N v))

/-- Antipodal quotient of the `(2k + 1)`-cube represented by subsets of `Fin (2 * k)`.
Two vertices are adjacent iff they differ in one coordinate or are complements. -/
def foldedCubeNeighbors (k : Nat) (u : Finset (Fin (2 * k))) :
    Finset (Finset (Fin (2 * k))) :=
  Finset.univ.filter fun v =>
    (u \ v).card + (v \ u).card = 1 ∨ v = Finset.univ \ u

/-- Dimension-uniform upper bound on normalized recoverable entropy for every
antipodal folded odd cube of dimension `2k + 1` (`k ≥ 1`), with `s = k / 2`. -/
def statement : Prop :=
  ∀ (k : Nat), 1 ≤ k →
    ∀ (h : Finset (Finset (Fin (2 * k))) → ℝ),
      Valid (foldedCubeNeighbors k) h →
      2 * h Finset.univ ≤
        ((4 ^ k + Nat.choose (2 * (k / 2)) (k / 2) *
          Nat.choose (2 * k - 2 * (k / 2)) (k - (k / 2)) : Nat) : ℝ)

end OddFoldedCubeUniform
```

[Independent scope and significance review](../../formal/reviews/odd-folded-cube-uniform.json)

<!-- END LEAN CLAIM -->
