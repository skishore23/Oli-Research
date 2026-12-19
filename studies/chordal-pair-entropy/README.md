# Exact forbidden-subgraph characterization of pairwise entropy on chordal graphs

Take three independent fair bits $u, v, w$, and let three observers $1, 2, 3$ see $(u, v)$, $(u, w)$, and $(v, w)$ respectively. Each observer sees $2$ bits and every pair sees $3$ bits. A fourth observer $D$ wants one fair bit that **each** of the three observers can recover individually. Any common function of observers $1$ and $2$ depends only on $u$, which is independent of observer $3$, so no such bit exists. Change only observer $3$ to $(u, v \oplus w)$: every singleton entropy ($2$) and every pairwise entropy ($3$) on the triangle stays identical, yet now $D = u$ works. In both triangles the total entropy is $3$ and every pairwise mutual information is $1$, while the triple-intersection dimension jumps from $0$ to $1$. Choosing that triple-intersection dimension $r = \max(\{0, \sigma\} \cup \{\ell_E : E \in P\})$ simultaneously for all pages $E$ attached to a shared triangle is the core mechanism of the proof below.

For a finite simple graph $G$ on `Fin n`, write $P(G)$ for the projection to vertices and edges of all full Shannon polymatroids on $2^{V(G)}$ ($h(\varnothing) = 0$, monotone, submodular), and write $E(G)$ for the Euclidean closure of the vertex-and-edge Shannon entropies (in bits) of all finite joint probability distributions indexed by $V(G)$. The Lean-checked theorem below classifies every finite chordal graph $G$:

$$E(G) = P(G) \iff G \text{ has neither } K_5 \text{ nor } H_6 \text{ as an induced subgraph},$$

where $H_6$ is the 6-vertex chordal graph consisting of a $K_4$ on $\{A, B, C, D\}$ together with two nonadjacent vertices $U, V$ whose neighborhoods in $H_6$ are $\{A, C, D\}$ and $\{B, C, D\}$.

## Context and attribution

This theorem resolves the chordal case of the pairwise marginal-scenario question posed by [Fritz and Chaves (arXiv:1112.4788, §8, Question 3)](https://arxiv.org/pdf/1112.4788#page=23) in its closure / Shannon-inequality-sufficiency formulation ($E(G) = P(G)$, rather than exact single-distribution realizability without closure), using the full Shannon polymatroid projection $P(G)$ as the outer test (note that checking pairwise consistency alone is strictly weaker). The negative direction builds on the four-variable non-Shannon information inequality of Zhang and Yeung, in the form stated in [Dougherty, Freiling, and Zeger (arXiv:1104.3602, Theorem 1)](https://arxiv.org/pdf/1104.3602#page=2), formalized from scratch via the Copy Lemma inside [`EntropyCore.lean`](../../formal/Publication/ChordalPairEntropy/EntropyCore.lean).

## Proof structure

The pure-kernel Lean 4.36.0 proof is organized into seven modular files (`Spec.lean` plus six proof modules) under [`formal/Publication/ChordalPairEntropy/`](../../formal/Publication/ChordalPairEntropy/):

1. **Shannon polymatroids, Copy Lemma, and obstructions ([`EntropyCore.lean`](../../formal/Publication/ChordalPairEntropy/EntropyCore.lean)):** Proves that every finite joint distribution yields a Shannon polymatroid, hence $E(G) \subseteq P(G)$ by compactness of the finite-dimensional polymatroid slice. Formalizes the Copy Lemma and the Zhang–Yeung inequality from scratch, eliminates the unobserved triple entropies $H(ACD)$ and $H(BCD)$ using only observed pairs via $L(X, Y) \le H(XCD)$, and exhibits an explicit full-polymatroid witness on $K_5$ and $H_6$ (pulled back to any host graph containing $K_5$ or $H_6$) whose observed functional equals $1 > 0$.
2. **Double-description one-page cone certificate ([`OnePageConeCert.lean`](../../formal/Publication/ChordalPairEntropy/OnePageConeCert.lean), [`OnePageCone.lean`](../../formal/Publication/ChordalPairEntropy/OnePageCone.lean)):** Certifies in 26 pure-kernel `decide`-checked double-description steps that every 12-dimensional rational vector satisfying the 37 page inequalities lies in the $\mathbb{Q}_{\ge 0}$-cone spanned by 23 explicit rays corresponding to the 15 one-dimensional and 8 two-dimensional binary-plane blocks. Proves that the book common-intersection choice $r = \max(\{0, \sigma\} \cup \{\ell_E\})$ satisfies all 37 slacks on every page $D \in P$, and proves density of rational full polymatroids in real full polymatroids via strict submodular perturbation.
3. **Binary subspace realization, gluing, and entropy closure ([`BinaryRealization.lean`](../../formal/Publication/ChordalPairEntropy/BinaryRealization.lean)):** Realizes any rational full polymatroid on a book $\{v_0, v_1, v_2\} \cup P$ (with $P$ independent) as scaled $\mathbb{F}_2$-subspace dimensions matching all vertices and observed edges by aligning every page's 23-block decomposition onto one canonical shared-triangle space $V_{\mathrm{tri}}$. Proves exact gluing of binary realizations across clique separators of size at most $2$, uniform linear-functional entropy realization in bits, and rational dilution into `InPairEntropyClosure G`.
4. **Chordal decomposition and assembly ([`ChordalDecomp.lean`](../../formal/Publication/ChordalPairEntropy/ChordalDecomp.lean), [`Proof.lean`](../../formal/Publication/ChordalPairEntropy/Proof.lean)):** Proves Dirac's minimal separator lemma (`minimal_sep_is_clique`) and full-component complete-neighbor existence (`exists_complete_neighbor_in_full_comp`) for chordal graphs, then performs strong induction on $|U|$: every induced subgraph $G[U]$ of a $\{K_5, H_6\}$-free chordal graph is either a clique of size $\le 4$, splits across a clique separator of size $\le 2$, or is a single book $\{v_0, v_1, v_2\} \cup P$ with $P$ independent. Combining both directions proves `ChordalPairEntropy.result : ChordalPairEntropy.statement`.

## Scope and limitations

- The theorem is restricted to **chordal** finite simple graphs $G$ on `Fin n` (for all $n \in \mathbb{N}$). Non-chordal graphs (chordless cycles of length $\ge 4$, and graphs containing them as induced subgraphs) are outside the scope of this theorem.
- Both $P(G)$ and $E(G)$ are defined over the observed coordinates $\{(v, w) : v = w \lor G.\mathrm{Adj}\ v\ w\}$, with entropy measured in base-2 bits (`log / log 2`) and $P(G)$ projecting full Shannon polymatroids on $2^{\mathrm{Fin}\ n}$ rather than only pairwise-consistent tables.
- The theorem uses only the standard Lean axioms `[propext, Classical.choice, Quot.sound]` with zero `sorry`, `admit`, or `native_decide`, and passes separate kernel replay via `leanchecker`.
- Independent external mathematical peer review and exhaustive archival priority checking remain open; counterexamples, simplifications, or pointers to prior work are welcome.

## Reproduction

```bash
cd formal
lake build Publication.ChordalPairEntropy.Proof
lake env leanchecker -v Publication.ChordalPairEntropy.Spec
lake env leanchecker -v Publication.ChordalPairEntropy.EntropyCore
lake env leanchecker -v Publication.ChordalPairEntropy.OnePageConeCert
lake env leanchecker -v Publication.ChordalPairEntropy.OnePageCone
lake env leanchecker -v Publication.ChordalPairEntropy.BinaryRealization
lake env leanchecker -v Publication.ChordalPairEntropy.ChordalDecomp
lake env leanchecker -v Publication.ChordalPairEntropy.Proof
```

<!-- BEGIN LEAN CLAIM -->

## Lean-checked claim

```lean
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Image

namespace ChordalPairEntropy

open scoped BigOperators

/-- A finite simple graph on `Fin n` is chordal if every simple cycle of length at least `4`
has a chord. -/
def IsChordal {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (L : Nat) (c : Fin L → Fin n) (hL : 4 ≤ L),
    Function.Injective c →
    (∀ i : Fin L, G.Adj (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) →
    ∃ i j : Fin L, i ≠ j ∧
      (i.val + 1) % L ≠ j.val ∧ (j.val + 1) % L ≠ i.val ∧
      G.Adj (c i) (c j)

/-- `G` contains an induced `K₅` (complete graph on five vertices). -/
def HasInducedK5 {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin 5 → Fin n, Function.Injective f ∧ ∀ i j : Fin 5, i ≠ j → G.Adj (f i) (f j)

/-- Adjacency relation of the six-vertex graph `H₆`: a `K₄` on `{0, 1, 2, 3}` together with two
nonadjacent vertices `4` (adjacent exactly to `{0, 2, 3}`) and `5` (adjacent exactly to
`{1, 2, 3}`). -/
def H6Adj (i j : Fin 6) : Prop :=
  i ≠ j ∧
  ((i.val < 4 ∧ j.val < 4) ∨
   (i.val = 4 ∧ (j.val = 0 ∨ j.val = 2 ∨ j.val = 3)) ∨
   (j.val = 4 ∧ (i.val = 0 ∨ i.val = 2 ∨ i.val = 3)) ∨
   (i.val = 5 ∧ (j.val = 1 ∨ j.val = 2 ∨ j.val = 3)) ∨
   (j.val = 5 ∧ (i.val = 1 ∨ i.val = 2 ∨ i.val = 3)))

/-- `G` contains an induced copy of `H₆`. -/
def HasInducedH6 {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin 6 → Fin n, Function.Injective f ∧ ∀ i j : Fin 6, G.Adj (f i) (f j) ↔ H6Adj i j

/-- A subset `S` of vertices is observed by `G` if it is a singleton or an edge of `G`. -/
def Observed {n : Nat} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  (∃ v, S = {v}) ∨ (∃ u v, G.Adj u v ∧ S = {u, v})

/-- A full polymatroid (Shannon-type set function) on `Fin n`: normalized at `∅`, monotone,
and submodular. -/
def IsPolymatroid {n : Nat} (h : Finset (Fin n) → ℝ) : Prop :=
  h ∅ = 0 ∧
  (∀ S T : Finset (Fin n), S ⊆ T → h S ≤ h T) ∧
  (∀ S T : Finset (Fin n), h (S ∪ T) + h (S ∩ T) ≤ h S + h T)

/-- A real vector `f` on `Finset (Fin n)` lies in the pairwise Shannon projection `P(G)` if it
agrees on all observed singletons and edges with some full polymatroid on `Fin n`. -/
def InPairPolymatroid {n : Nat} (G : SimpleGraph (Fin n)) (f : Finset (Fin n) → ℝ) : Prop :=
  ∃ h : Finset (Fin n) → ℝ, IsPolymatroid h ∧ ∀ S : Finset (Fin n), Observed G S → h S = f S

/-- Probability mass function on `Fin m`. -/
def IsProbDist {m : Nat} (p : Fin m → ℝ) : Prop :=
  (∀ ω : Fin m, 0 ≤ p ω) ∧ (∑ ω : Fin m, p ω) = 1

/-- Tuple of vertex values observed on subset `S` (zeroed outside `S`). -/
def restrictObs {n m : Nat} (X : Fin n → Fin m → Nat) (S : Finset (Fin n)) (ω : Fin m) :
    Fin n → Nat :=
  fun v => if v ∈ S then X v ω else 0

/-- Joint Shannon entropy (in bits) of the random variables `(X v)_{v ∈ S}` under finite
probability mass function `p` on `Fin m`. -/
noncomputable def subsetEntropy {n m : Nat} (p : Fin m → ℝ) (X : Fin n → Fin m → Nat)
    (S : Finset (Fin n)) : ℝ :=
  (∑ y ∈ Finset.univ.image (restrictObs X S),
    Real.negMulLog (∑ ω ∈ Finset.univ.filter (fun ω => restrictObs X S ω = y), p ω)) /
    Real.log 2

/-- A vector `f` lies in the pairwise entropy closure `E(G)` if for every `ε > 0` there is a
finite joint probability distribution whose Shannon entropies (in bits) lie within `ε` of `f`
on every singleton and every edge of `G`. -/
def InPairEntropyClosure {n : Nat} (G : SimpleGraph (Fin n)) (f : Finset (Fin n) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (m : Nat) (p : Fin m → ℝ) (X : Fin n → Fin m → Nat),
      IsProbDist p ∧
      ∀ S : Finset (Fin n), Observed G S → |subsetEntropy p X S - f S| < ε

/-- Classification of chordal pairwise-entropy scenarios (Fritz–Chaves §8, Question 3):
for every finite simple chordal graph `G`, the singleton-and-edge projection of the full
Shannon polymatroid cone equals the closure of finite-distribution pairwise entropies if and
only if `G` contains neither `K₅` nor `H₆` as an induced subgraph. -/
def statement : Prop :=
  ∀ (n : Nat) (G : SimpleGraph (Fin n)), IsChordal G →
    ((∀ f : Finset (Fin n) → ℝ, InPairPolymatroid G f ↔ InPairEntropyClosure G f) ↔
      (¬ HasInducedK5 G ∧ ¬ HasInducedH6 G))

end ChordalPairEntropy
```

[Independent scope and significance review](../../formal/reviews/chordal-pair-entropy.json)

<!-- END LEAN CLAIM -->
