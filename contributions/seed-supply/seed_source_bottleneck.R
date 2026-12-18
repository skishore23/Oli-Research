# Base R implementation of the seed-source-bottleneck v0.2.0 interface.
# Reference: Justin D. Hart, https://doi.org/10.5281/zenodo.21971057
# Edges and returned indices are zero-based. See README for numerical limits.
seed_source_bottleneck <- function(demands, supplies, edges) {
  check_vector <- function(x) {
    is.numeric(x) && is.null(dim(x)) && length(x) > 0L && all(is.finite(x))
  }
  if (!check_vector(demands) || length(demands) > 20L || any(demands <= 0))
    stop("expected 1 to 20 finite positive demands")
  if (!check_vector(supplies) || any(supplies < 0))
    stop("expected at least one finite nonnegative supply")

  n <- length(demands)
  m <- length(supplies)
  if (is.list(edges) && !is.data.frame(edges)) {
    if (!all(vapply(edges, function(e) check_vector(e) && length(e) == 2L, logical(1))))
      stop("expected [source, site] pairs")
    edges <- matrix(as.numeric(unlist(edges)), ncol = 2L, byrow = TRUE)
  }
  if (!is.matrix(edges) || !is.numeric(edges) || ncol(edges) != 2L ||
      any(!is.finite(edges)) || any(edges != trunc(edges)) || any(edges < 0) ||
      any(edges[, 1L] >= m) || any(edges[, 2L] >= n))
    stop("expected zero-based integer [source, site] pairs in range")

  # One bit per site, not per source. Repeated edges have no effect.
  serves <- integer(m)
  for (k in seq_len(nrow(edges))) {
    j <- edges[k, 1L] + 1L
    serves[j] <- bitwOr(serves[j], bitwShiftL(1L, edges[k, 2L]))
  }

  # Vectorize over all nonempty cuts. Accumulate weights in input order
  # to match the reference binary64 sums. Count a shared supplier once.
  masks <- seq_len(2^n - 1L)
  bits <- bitwShiftL(1L, seq_len(n) - 1L)
  demand <- supply <- numeric(length(masks))
  for (i in seq_len(n))
    demand <- demand + demands[i] * (bitwAnd(masks, bits[i]) != 0L)
  for (j in which(serves != 0L & supplies != 0))
    supply <- supply + supplies[j] * (bitwAnd(masks, serves[j]) != 0L)
  if (!is.finite(demand[length(masks)]) || !is.finite(supply[length(masks)]))
    stop("aggregate demand or eligible supply exceeds the finite range")
  ratios <- supply / demand

  # Lexicographic order of increasing site lists, shorter prefix first.
  sites <- function(mask) which(bitwAnd(mask, bits) != 0L) - 1L
  precedes <- function(a, b) {
    k <- seq_len(min(length(a), length(b)))
    diff <- which(a[k] != b[k])
    if (length(diff)) a[diff[1L]] < b[diff[1L]] else length(a) < length(b)
  }

  # Preserve v0.2.0's cap, initial witness and sequential near-tie rule.
  best <- 1
  winner <- length(masks)
  for (mask in masks) {
    value <- ratios[mask]
    if (value < best - 1e-14 ||
        (winner != 1L && abs(value - best) <= 1e-14 &&
         precedes(sites(mask), sites(winner)))) {
      best <- value
      winner <- mask
    }
  }

  # Halfway at 12 decimal places means an odd multiple of 2^-13
  # for a binary fraction. The reference rounds these ties upward.
  round12 <- function(x) {
    if ((x * 8192) %% 2 == 1) return((floor(x * 1e12) + 1) / 1e12)
    as.numeric(sprintf("%.12f", x))
  }
  share <- min(1, best)
  list(
    common_fulfillment_fraction = round12(share),
    full_fulfillment_feasible = share >= 1 - 1e-12,
    bottleneck_site_indices = sites(winner),
    eligible_supply_indices = which(bitwAnd(serves, winner) != 0L) - 1L,
    bottleneck_ratio = round12(best),
    scope = "continuous one-period frozen binary-eligibility supply network"
  )
}
