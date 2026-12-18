# Seed-source bottlenecks in base R

Two sites need four units each. The first can draw only from a supplier
with three units. The second can draw only from another supplier with ten.
There are thirteen units for eight units of demand, but no transfer route
for the surplus. **75%** is the largest share both sites can receive.

Run this from the directory containing [seed_source_bottleneck.R](seed_source_bottleneck.R).
Only base R is needed.

```r
source("seed_source_bottleneck.R")
seed_source_bottleneck(c(4, 4), c(3, 10), list(c(0, 0), c(1, 1)))
```

| Output | Value |
|---|---|
| `common_fulfillment_fraction` | 0.75 |
| `full_fulfillment_feasible` | FALSE |
| `bottleneck_site_indices` | 0 |
| `eligible_supply_indices` | 0 |
| `bottleneck_ratio` | 0.75 |

The result also includes the reference scope string. Edges are **zero-based**
pairs of source and site, in that order. Use a list of pairs or a two-column
numeric matrix. To index an R vector with a returned index, add one.
Use `list()` for no edges. Repeated edges count once. Demand must be positive,
supply nonnegative, and both vectors nonempty. Inputs and aggregate sums
must be finite. Supply is divisible within one period under fixed eligibility.

## What the function checks

For each nonempty set of sites, divide the combined capacity of the sources
that can reach those sites by their combined demand. Count each source once.
The minimum, capped at one, gives the common share. Site masks allow up to
20 sites, or 1,048,575 nonempty subsets. The number of suppliers is independent
of the mask width. Runtime and memory grow exponentially in the number of sites.

The port follows the [Python runner](https://github.com/jdhart81/viridis-canon/blob/7d0a489c24b0ca21b1d723c49abe3f505eeb7435/series/SSBC/runner.py#L34-L57)
for compatibility. It starts with all sites and a ratio of one, so the
reported ratio can be capped even when every cut has surplus. It visits
subsets in increasing mask order and prefers the lexicographically earlier
site list on ties within $10^{-14}$. Outputs are rounded to 12 decimal places.

**A TRUE flag can hide a small shortage.** Both runners test the unrounded
share against $1-10^{-12}$. With one source, one site and the only edge,
try `seed_source_bottleneck(2^40, 2^40 - 1, list(c(0, 0)))`.

| Shortfall from demand $2^{40}$ | Exact full supply | Runner flag | Displayed share |
|---:|:---:|:---:|---:|
| 0 | Yes | TRUE | 1 |
| 1 | No | TRUE | 0.999999999999 |
| 2 | No | FALSE | 0.999999999998 |

The one-unit gap has exact relative size $2^{-40}$. It is below the flag's
tolerance. For exact feasibility use the original cut inequalities. This
distinction concerns the numerical interface. The [Lean statement C2](https://github.com/jdhart81/viridis-canon/blob/7d0a489c24b0ca21b1d723c49abe3f505eeb7435/series/SSBC/PaperFormalization.lean#L43-L50)
compares real totals directly.

## Reproduce the comparison

Run `Rscript --vanilla tests.R` for the [local controls](tests.R). For the
[full check](check.py), use Python 3.12, Git and Rscript on PATH. The
script verifies the four upstream input hashes before importing the two
Python reference files.

```sh
git clone https://github.com/jdhart81/viridis-canon.git canon
git -C canon checkout --detach 7d0a489c24b0ca21b1d723c49abe3f505eeb7435
python3 -IB check.py canon
```

The [recorded run](replay.txt) used R 4.5.3 and Python 3.12.8. All outputs
matched for the published example and 93 accepted cases in the upstream
fixture. Seven invalid cases were rejected, without comparing error prose.
For each of the 16 two-source, two-site graphs, each demand in 1–3 and each
supply in 0–3, we checked the fields against Python, the common share against
rational cuts within $10^{-12}$, and the flag against enumerated integer
routes. All 2,304 checks passed. These are finite tests of compatibility.

## Source and credit

Oli Project, *Seed-source bottlenecks in base R*. AI-assisted implementation
for [Viridis Canon issue 122](https://github.com/jdhart81/viridis-canon/issues/122)
using the [v0.2.0 interface](https://github.com/jdhart81/viridis-canon/blob/7d0a489c24b0ca21b1d723c49abe3f505eeb7435/series/SSBC/function.json).
The model and reference behavior come from Justin D. Hart, [*The Seed-Source
Bottleneck Certificate*](https://doi.org/10.5281/zenodo.21971057), and Viridis
Canon (Viridis LLC). Its [Run-130 certificate](https://github.com/jdhart81/viridis-canon/blob/7d0a489c24b0ca21b1d723c49abe3f505eeb7435/certificates/README.md#L12)
has depth `substantial` and covers sealed Lean statements. The R code has
no formal certification or field validation. No claim of upstream adoption.
