"""Independent literal audit of exact original row/quota domains.

This verifier uses one global count recurrence. It does not import the
composition operator or use its row components, cache, or messages.
"""

from bisect import bisect_left
from collections import defaultdict
from dataclasses import dataclass
from functools import cache
from math import comb
from time import monotonic

EXACT = "EXACT"
INFEASIBLE = "INFEASIBLE"
UNKNOWN = "UNKNOWN"


class WorkLimit(Exception):
    """The independent calculation did not complete within its own budget."""


def require(condition, message):
    if not condition:
        raise ValueError(message)


def labels(mask):
    while mask:
        unit = mask & -mask
        yield unit.bit_length() - 1
        mask ^= unit


@dataclass(frozen=True)
class LiteralProblem:
    fixed: int
    eligible: int
    rows: tuple
    categories: tuple
    allowed: tuple
    remaining: tuple
    pools: tuple


def bind_literal(fixed, eligible, rows, categories, *, width):
    """Bind literal labels before examining any submitted claims."""
    require(type(width) is int and width > 0, "width must be a positive original label count")
    full = (1 << width) - 1

    def mask_in_width(mask):
        return type(mask) is int and 0 <= mask <= full

    require(
        mask_in_width(fixed) and mask_in_width(eligible) and not (fixed & eligible),
        "original selected and eligible masks must be disjoint and in range",
    )
    rows = tuple((mask, tuple(values)) for mask, values in rows)
    categories = tuple((mask, quota) for mask, quota in categories)
    allowed, remaining = [], []
    owners = {}
    for i, (mask, quota) in enumerate(categories):
        require(
            mask_in_width(mask) and type(quota) is int and quota >= 0,
            "invalid typed category descriptor",
        )
        for site in labels(mask & (fixed | eligible)):
            require(site not in owners, "a physical site belongs to more than one active category")
            owners[site] = i
        remaining.append(quota - (fixed & mask).bit_count())
    require(all(site in owners for site in labels(eligible)), "untyped eligible original label")

    for mask, values in rows:
        require(
            mask_in_width(mask) and all(type(n) is int and n >= 0 for n in values),
            "invalid literal row domain",
        )
        already = (fixed & mask).bit_count()
        available = (eligible & mask).bit_count()
        allowed.append(
            tuple(sorted({n - already for n in values if 0 <= n - already <= available}))
        )

    pools = defaultdict(int)
    for site in labels(eligible):
        literal = 1 << site
        signature = sum(1 << i for i, (row, _) in enumerate(rows) if row & literal)
        pools[owners[site], signature] |= literal
    return LiteralProblem(
        fixed,
        eligible,
        rows,
        categories,
        tuple(allowed),
        tuple(remaining),
        tuple((category, signature, mask) for (category, signature), mask in sorted(pools.items())),
    )


def count_literal(problem, *, max_states=250_000, max_transitions=2_000_000, max_seconds=12.0):
    """Count all globally viable literal occupancies with an independent work bound."""
    require(
        type(max_states) is int
        and max_states > 0
        and type(max_transitions) is int
        and max_transitions > 0
        and type(max_seconds) in (float, int)
        and 0 < max_seconds < float("inf"),
        "invalid independent work limit",
    )
    deadline = monotonic() + max_seconds
    row_count, category_count = len(problem.rows), len(problem.categories)
    zero = [None] * category_count
    work = []
    for number, (category, signature, pool) in enumerate(problem.pools):
        if signature:
            work.append((number, category, pool.bit_count(), tuple(labels(signature))))
        else:
            zero[category] = (number, pool.bit_count())

    # Use a global search order independent of native row-component order.
    work.sort(key=lambda item: (-len(item[3]), item[2], item[1], item[0]))
    states, transitions = 0, 0
    empty = (0, 0, 0, 0)

    def disposition(status, count=None, subsets=None, forced=None, dropped=None, reason=None):
        return {
            "status": status,
            "occupancy_count": count,
            "subset_count": subsets,
            "force": forced,
            "drop": dropped,
            "states": states,
            "transitions": transitions,
            "reason": reason,
        }

    if any(not allowed for allowed in problem.allowed) or any(q < 0 for q in problem.remaining):
        return disposition(INFEASIBLE, 0, 0)

    base_categories = [entry[1] if entry else 0 for entry in zero]
    suffix_rows = [[0] * row_count for _ in range(len(work) + 1)]
    suffix_categories = [base_categories.copy() for _ in range(len(work) + 1)]
    for i in range(len(work) - 1, -1, -1):
        _, category, capacity, axes = work[i]
        suffix_rows[i] = suffix_rows[i + 1].copy()
        suffix_categories[i] = suffix_categories[i + 1].copy()
        suffix_categories[i][category] += capacity
        for axis in axes:
            suffix_rows[i][axis] += capacity

    @cache
    def visit(i, counts, budget):
        # Return occupancy count, physical support count, and whether each
        # literal pool can attain a positive or a non-full occupancy.
        nonlocal states, transitions
        states += 1
        if states > max_states or monotonic() >= deadline:
            raise WorkLimit("independent state or wall limit")
        if any(n < 0 or n > left for n, left in zip(budget, suffix_categories[i], strict=True)):
            return empty
        for axis, placed in enumerate(counts):
            allowed = problem.allowed[axis]
            fitting = bisect_left(allowed, placed)
            if fitting == len(allowed) or allowed[fitting] > placed + suffix_rows[i][axis]:
                return empty

        if i == len(work):
            subsets, positive, nonfull = 1, 0, 0
            for category, entry in enumerate(zero):
                if entry is None:
                    continue
                number, capacity = entry
                take = budget[category]
                subsets *= comb(capacity, take)
                if take:
                    positive |= 1 << number
                if take < capacity:
                    nonfull |= 1 << number
            return 1, subsets, positive, nonfull

        number, category, size, axes = work[i]
        low = max(0, budget[category] - suffix_categories[i + 1][category])
        high = min(size, budget[category], *(problem.allowed[r][-1] - counts[r] for r in axes))
        occupancies, subsets, positive, nonfull = 0, 0, 0, 0
        for take in range(low, high + 1):
            transitions += 1
            if transitions > max_transitions or monotonic() >= deadline:
                raise WorkLimit("independent transition or wall limit")
            left = list(budget)
            left[category] -= take
            totals = list(counts)
            for axis in axes:
                totals[axis] += take
            children, physical, child_positive, child_nonfull = visit(
                i + 1, tuple(totals), tuple(left)
            )
            if not children:
                continue
            occupancies += children
            subsets += comb(size, take) * physical
            positive |= child_positive | ((1 << number) if take else 0)
            nonfull |= child_nonfull | ((1 << number) if take < size else 0)
        return occupancies, subsets, positive, nonfull

    try:
        occupancies, subsets, positive, nonfull = visit(0, (0,) * row_count, problem.remaining)
    except (WorkLimit, RecursionError) as error:
        return disposition(UNKNOWN, reason=str(error))
    if not occupancies:
        return disposition(INFEASIBLE, 0, 0)
    force, drop = 0, 0
    for i, (_, _, pool) in enumerate(problem.pools):
        if not nonfull >> i & 1:
            force |= pool
        if not positive >> i & 1:
            drop |= pool
    return disposition(EXACT, occupancies, subsets, force, drop)


def verify_witness(problem, witness, occupancy):
    require(
        type(witness) is int
        and witness >= 0
        and (witness & problem.fixed) == problem.fixed
        and not (witness & ~(problem.fixed | problem.eligible)),
        "witness leaves its original physical scope",
    )
    chosen = witness & problem.eligible
    require(
        isinstance(occupancy, (tuple, list))
        and all(type(n) is int and n >= 0 for n in occupancy)
        and tuple(occupancy) == tuple((chosen & mask).bit_count() for _, _, mask in problem.pools),
        "literal witness does not lift the claimed occupancy vector",
    )
    require(
        all((witness & mask).bit_count() in totals for mask, totals in problem.rows)
        and all((witness & mask).bit_count() == quota for mask, quota in problem.categories),
        "witness does not satisfy the original allowed counts and exact category totals",
    )


def literal_components(problem):
    """Rebuild the row partition from shared eligible original sites."""
    neighbors = [set() for _ in problem.rows]
    for _, signature, _ in problem.pools:
        axes = set(labels(signature))
        for row in axes:
            neighbors[row].update(axes - {row})
    remaining = set(range(len(problem.rows)))
    groups = []
    while remaining:
        root = min(remaining)
        remaining.remove(root)
        reached = [root]
        for row in reached:
            following = sorted(neighbors[row] & remaining)
            remaining.difference_update(following)
            reached.extend(following)
        groups.append(tuple(sorted(reached)))
    return tuple(groups)


def verify_result(
    fixed,
    eligible,
    rows,
    categories,
    result,
    *,
    width,
    expected_status=None,
    max_arity=None,
    max_states=250_000,
    max_transitions=2_000_000,
    max_seconds=12.0,
):
    """Check one submitted result, explicitly retaining any independent incompleteness."""
    problem = bind_literal(fixed, eligible, rows, categories, width=width)
    status = result["status"]
    require(status in {EXACT, INFEASIBLE, UNKNOWN}, "invalid operator disposition")
    if expected_status is not None:
        require(
            status == expected_status,
            "operator disposition differs from registered fixture expectation",
        )
    raw_pools = tuple(tuple(item) for item in result["pools"])
    require(
        all(
            len(item) == 3 and all(type(value) is int and value >= 0 for value in item)
            for item in raw_pools
        ),
        "malformed original-typed pool descriptors",
    )
    early_arity = max_arity is not None and len(problem.rows) > max_arity
    if early_arity:
        require(
            status == UNKNOWN and not raw_pools and not result.get("components"),
            "early arity stop made an original-domain claim",
        )
    else:
        require(
            raw_pools == problem.pools,
            "operator pools do not match current original coordinates and signatures",
        )
        if status == EXACT or result.get("components"):
            proposed = tuple(tuple(group) for group in result["components"])
            require(
                all(all(type(row) is int for row in group) for group in proposed)
                and tuple(sorted(tuple(sorted(group)) for group in proposed))
                == literal_components(problem),
                "operator row components do not match shared original eligible incidence",
            )

    nulls = ("witness", "occupancy_witness", "force", "drop")
    if status == UNKNOWN:
        require(
            all(result[name] is None for name in (*nulls, "occupancy_count", "subset_count")),
            "incomplete output included an exact count, native mask or witness",
        )
        return {
            "verification_status": "VERIFIED_UNKNOWN_CONTRACT",
            "operator_status": UNKNOWN,
            "independent_status": None,
        }
    if status == INFEASIBLE:
        require(
            all(result[name] is None for name in nulls)
            and type(result["occupancy_count"]) is int
            and result["occupancy_count"] == 0
            and type(result["subset_count"]) is int
            and result["subset_count"] == 0,
            "empty domain has an invalid answer lift or count",
        )
    else:
        require(
            all(
                type(result[name]) is int and result[name] >= 0
                for name in ("occupancy_count", "subset_count", "force", "drop")
            )
            and 0 < result["occupancy_count"] <= result["subset_count"]
            and not (result["force"] & result["drop"])
            and not ((result["force"] | result["drop"]) & ~eligible),
            "invalid exact counts or deduction masks",
        )
        verify_witness(problem, result["witness"], result["occupancy_witness"])
        require(
            (result["witness"] & result["force"]) == result["force"]
            and not (result["witness"] & result["drop"]),
            "valid witness contradicts the claimed literal deduction",
        )

    independent = count_literal(
        problem, max_states=max_states, max_transitions=max_transitions, max_seconds=max_seconds
    )
    if independent["status"] == UNKNOWN:
        return {
            "verification_status": "INDEPENDENT_UNKNOWN",
            "operator_status": status,
            "independent_status": UNKNOWN,
            "independent": independent,
        }
    require(
        all(
            result[name] == independent[name]
            for name in ("status", "occupancy_count", "subset_count", "force", "drop")
        ),
        "independent exact original count or deduction differs",
    )
    return {
        "verification_status": "VERIFIED_EXACT_LITERAL_DOMAIN",
        "operator_status": status,
        "independent_status": independent["status"],
        "independent": independent,
    }
