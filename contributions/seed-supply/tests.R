# Run from this directory with Rscript --vanilla tests.R
source("seed_source_bottleneck.R")
f <- seed_source_bottleneck
demo <- f(c(4, 4), c(3, 10), list(c(0, 0), c(1, 1)))
stopifnot(identical(demo, list(
  common_fulfillment_fraction = 0.75, full_fulfillment_feasible = FALSE,
  bottleneck_site_indices = 0L, eligible_supply_indices = 0L,
  bottleneck_ratio = 0.75,
  scope = "continuous one-period frozen binary-eligibility supply network"
)))
stopifnot(identical(demo, f(c(4, 4), c(3, 10), rbind(c(1, 1), c(0, 0), c(0, 0)))))
stopifnot(identical(f(1, 1, list())$eligible_supply_indices, integer(0)))
stopifnot(identical(f(1, rep(1, 40), list(c(39, 0)))$eligible_supply_indices, 39L))
stopifnot(f(8192, 1, list(c(0, 0)))$common_fulfillment_fraction == 0.000122070313)
# Prefix tie between [0] and [0,1]. A source shared by two sites counts only once.
stopifnot(identical(f(c(2, 2), c(1, 1), list(c(0, 0), c(1, 1)))$bottleneck_site_indices, 0L))
shared <- f(c(2, 2), 2, list(c(0, 0), c(0, 1)))
stopifnot(shared$common_fulfillment_fraction == 0.5)
# [1] and [0,2] both achieve 1/2. Their union [0,1,2] precedes both.
tie <- f(c(1, 2, 1), c(1, 1), list(c(0, 0), c(0, 2), c(1, 1)))
stopifnot(identical(tie$bottleneck_site_indices, 0:2))
for (gap in 0:2) {
  x <- f(2^40, 2^40 - gap, list(c(0, 0)))
  stopifnot(identical(x$full_fulfillment_feasible, gap <= 1))
  if (gap == 1) stopifnot(x$common_fulfillment_fraction < 1)
}
bad <- function(...) inherits(try(f(...), silent = TRUE), "try-error")
stopifnot(
  bad(numeric(), 1, list()), bad(rep(1, 21), 1, list()),
  bad(0, 1, list()), bad(1, -1, list()), bad(1, numeric(), list()),
  bad(NA_real_, 1, list()), bad(1, Inf, list()), bad(1, 1, list(c(0, 1))),
  bad(1, 1, list(c(0.5, 0))), bad(1, 1, list(c(0, -1))),
  bad(1, 1, list(c(0, 0, 0))), bad(1, 1, matrix(1, ncol = 1)),
  bad(c(1e308, 1e308), 1, list())
)
cat("Base R controls passed\n")
