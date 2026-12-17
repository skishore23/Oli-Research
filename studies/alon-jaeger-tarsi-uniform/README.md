# Uniform exponential Alon–Jaeger–Tarsi bounds for all primes $p \ge 5$

Take the prime field $\mathbb{F}_5$ and the $12 \times 12$ invertible matrix $M \in \mathrm{GL}_{12}(\mathbb{F}_5)$ built from six $2 \times 2$ Hadamard blocks $\bigl(\begin{smallmatrix} 1 & 1 \\ 1 & -1 \end{smallmatrix}\bigr)$. For any pair of forbidden vectors $c, d \in \mathbb{F}_5^{12}$, the row product $\prod_{r=1}^{12} (MX)_r = \prod_{i=1}^6 (X_{2i-1}^2 - X_{2i}^2)$ retains the monomial $X_1^2 X_3^2 X_5^2 X_7^2 X_9^2 X_{11}^2$; multiplying by $\prod_{i=1}^{12} X_i$ gives exponent vector $(3,1,\dots,3,1)$ with every exponent strictly below $5$, which prevents $\prod_i (X_i - c_i)\prod_r ((MX)_r - d_r)$ from vanishing on all of $\mathbb{F}_5^{12}$ and guarantees a point $x$ avoiding both $c$ and $d$. By contrast, weakening $p \ge 5$ to $p = 3$ fails already at $n = 2$: for $M = \bigl(\begin{smallmatrix} 1 & 1 \\ 1 & -1 \end{smallmatrix}\bigr) \in \mathrm{GL}_2(\mathbb{F}_3)$, every nowhere-zero $x \in \{1, 2\}^2$ satisfies either $x_1 + x_2 = 0$ or $x_1 - x_2 = 0$ in $\mathbb{F}_3$; similarly, dropping `IsUnit M.det` fails trivially at $M = 0$ for $c = d = 0$.

The Lean-checked theorem below establishes simultaneously for **every prime $p \ge 5$**, **every dimension $0 \le n \le 7 \cdot 2^{p-4} - 2$**, and **every invertible matrix $M \in \mathrm{GL}_n(\mathbb{F}_p)$** that both the modular two-basis group-ring product $\prod_i (1 - g^{e_i}) \prod_r (1 - g^{M_r}) \in \mathbb{F}_p[\mathbb{F}_p^n]$ is nonzero and **inhomogeneous Alon–Jaeger–Tarsi** holds (and hence ordinary homogeneous AJT at $c = d = 0$).

## Uniform bound and comparison

| Source | Conclusion | Uniform bound ($p \ge 5$) | $p = 5$ | $p = 7$ | $p = 11$ | $p = 79$ |
|---|---|---:|---:|---:|---:|---:|
| Yu (1999) | Homogeneous AJT | $n < 2^{p-2} = 4 \cdot 2^{p-4}$ | 7 | 31 | 511 | $4 \cdot 2^{75} - 1$ |
| Zeng–Liu–Ratnavelu (Aug 2026) | Homogeneous AJT | $n \le 2^{p-2}$ *(uniform)* | 8 *(10 special)* | 32 | 512 | $4 \cdot 2^{75}$ |
| **This theorem (Lean 4.36.0)** | **Group-ring nonvanishing & inhomogeneous AJT** | **$n \le 7 \cdot 2^{p-4} - 2$** | **12** | **54** | **894** | **$7 \cdot 2^{75} - 2$** |

Asymptotically, $7 \cdot 2^{p-4} - 2$ improves the uniform exponential threshold by **75%** over $2^{p-2}$ across every prime $p \ge 5$, while certifying the strictly stronger group-ring nonvanishing and inhomogeneous AJT conclusions purely algebraically with no finite search. See the [standalone manuscript and literature audit](MANUSCRIPT.md) for the complete mathematical writeup and bibliography.

## Proof structure

1. **Truncated squarefree-differential framework ([`GeneralRigidity.lean`](../../formal/Publication/AlonJaegerTarsiUniform/GeneralRigidity.lean)):** Work in $\mathbb{F}_p[X_1, \dots, X_n]/(X_1^p, \dots, X_n^p)$ via the truncation map $\operatorname{trunc}_p$. For $B = M^{-1}$ and directional derivatives $D_r = \sum_i B_{ir} \partial_i$, the truncated row product $Q = \operatorname{trunc}_p(\prod_r (MX)_r)$ is nonzero, homogeneous of degree $n$, and annihilated by $D_r^2$ for all $r$. If $\operatorname{trunc}_p((\prod_i X_i) Q) = 0$, every surviving monomial of $Q$ must have maximum exponent equal to $p - 1$.
2. **Support reduction and general equality rigidity ([`GeneralRigidity.lean`](../../formal/Publication/AlonJaegerTarsiUniform/GeneralRigidity.lean)):** Differentiating once in a maximum-support monomial set $S$ ($|S| = s$) lowers the common exponent cap from $a$ to $a - 1$ while preserving $D'^2 U = 0$ for an invertible $s \times s$ restriction $B'$, forcing $d - s \le s$. When $d = 2s$, analyzing the $s$ dual lines of $B_{S, \cdot}$ projected onto $S \setminus \{i_0\}$ forces a vertical column for every $i_0 \in S$, hence $U = c \prod_{i \in S} X_i$ (all exponents $\le 1$). Therefore equality $d = 2s$ is excluded whenever every monomial of $U$ has an exponent $\ge 2$, yielding the strict recurrence $d \ge 2(d - s) + 1$ at every step.
3. **Capped degree-5 exclusion and induction ([`Proof.lean`](../../formal/Publication/AlonJaegerTarsiUniform/Proof.lean)):** For any homogeneous degree-5 squarefree-differential polynomial $Q$ over $\mathbb{F}_p$ ($p \ge 5$) whose surviving monomials all have maximum exponent equal to $3$, the symmetric 5-tensor $T_{abcde} = (\partial_a \partial_b \partial_c \partial_d \partial_e Q)(0)$ satisfies three differential identities relating $b_{ij} = T_{iiijj}$ and $A_{ijk} = T_{iiijk}$ to the entrywise squares $L_i = u_i^{\circ 2}$ of the rows $u_i = B_{i,\cdot}$. Eliminating $b_{ji}$ across independent square lines, collapsing proportional-square classes via Fermat's Little Theorem and row independence, and polarizing the cubic identity on 2D square lines via $M = B^{-1}$ forces $Q = 0$. Hence $g_3 \ge 6$ and induction along $g_a \ge 2 g_{a-1} + 1$ yields $g_{p-1} \ge 7 \cdot 2^{p-4} - 1$.
4. **Algebraic consequences ([`GeneralRigidity.lean`](../../formal/Publication/AlonJaegerTarsiUniform/GeneralRigidity.lean), [`Proof.lean`](../../formal/Publication/AlonJaegerTarsiUniform/Proof.lean)):** Nonvanishing of $\operatorname{trunc}_p((\prod_i X_i)(\prod_r (MX)_r))$ transfers to `twoBasisProd M ≠ 0` via the group-algebra isomorphism $X_i \mapsto 1 - g^{e_i}$ and to `SatisfiesInhomAJT M` via Combinatorial Nullstellensatz reduction $X_i^p = X_i$.

## Scope and limitations

- The public Lean claim `AlonJaegerTarsiUniform.statement` certifies `twoBasisProd M ≠ 0 ∧ SatisfiesInhomAJT M` for every prime $p \ge 5$, every $n$ with $n + 2 \le 7 \cdot 2^{p-4}$, and every $M \in \mathrm{GL}_n(\mathbb{F}_p)$. The intermediate truncated-polynomial nonvanishing theorem `trunc_leading_ne_zero_7exp` is proved inside [`Proof.lean`](../../formal/Publication/AlonJaegerTarsiUniform/Proof.lean) as the engine driving both conjuncts.
- The general Alon–Jaeger–Tarsi conjecture for arbitrary $n$ at open primes ($5 \le p \le 61$ and $p = 79$) remains open. The first open dimension for this method at $p = 5$ is $n = 13$.
- Independent external mathematical peer review and exhaustive archival priority verification remain open; corrections and pointers to related work are welcome.

<!-- BEGIN LEAN CLAIM -->

## Lean-checked claim

```lean
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace AlonJaegerTarsiUniform

open scoped BigOperators

/-- A matrix `M : Matrix (Fin n) (Fin n) (ZMod p)` satisfies inhomogeneous AJT if for all
forbidden vectors `c, d : Fin n → ZMod p`, there exists `x : Fin n → ZMod p` with
`x i ≠ c i` and `(M.mulVec x) i ≠ d i` for every `i : Fin n`. -/
def SatisfiesInhomAJT {p n : Nat} (M : Matrix (Fin n) (Fin n) (ZMod p)) : Prop :=
  ∀ c d : Fin n → ZMod p, ∃ x : Fin n → ZMod p,
    (∀ i, x i ≠ c i) ∧ (∀ i, (M.mulVec x) i ≠ d i)

/-- The two-basis group-ring product `∏ i, (1 - g^{eᵢ}) * ∏ i, (1 - g^{aᵢ})` in
`ZMod p[Fin n → ZMod p]`, where `eᵢ` are standard basis vectors and `aᵢ` are the rows of `M`. -/
noncomputable def twoBasisProd {p n : Nat} (M : Matrix (Fin n) (Fin n) (ZMod p)) :
    AddMonoidAlgebra (ZMod p) (Fin n → ZMod p) :=
  (∏ i : Fin n, (1 - AddMonoidAlgebra.single (Pi.single i (1 : ZMod p)) (1 : ZMod p))) *
  (∏ i : Fin n, (1 - AddMonoidAlgebra.single (fun j => M i j) (1 : ZMod p)))

/-- Dimension-uniform exponential lower bound for the Alon–Jaeger–Tarsi problem:
for every prime `p ≥ 5`, every dimension `n` with `n + 2 ≤ 7 * 2 ^ (p - 4)`, and every
invertible matrix `M ∈ GL_n(ZMod p)`, the mod-`p` two-basis group-ring product is nonzero
and inhomogeneous AJT (hence homogeneous AJT at `c = d = 0`) holds for `M`. -/
def statement : Prop :=
  ∀ (p n : Nat), Nat.Prime p → 5 ≤ p → n + 2 ≤ 7 * 2 ^ (p - 4) →
    ∀ (M : Matrix (Fin n) (Fin n) (ZMod p)), IsUnit M.det →
      twoBasisProd M ≠ 0 ∧ SatisfiesInhomAJT M

end AlonJaegerTarsiUniform
```

[Independent scope and significance review](../../formal/reviews/alon-jaeger-tarsi-uniform.json)

<!-- END LEAN CLAIM -->
