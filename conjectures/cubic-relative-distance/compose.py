"""Exact bounded composition of native row-cardinality and category constraints."""

from bisect import bisect_left
from dataclasses import dataclass
from math import comb


class _LimitReached(Exception):
    pass


@dataclass
class _Work:
    max_states: int
    max_transitions: int
    states: int = 0
    transitions: int = 0

    def state(self):
        if self.states == self.max_states:
            raise _LimitReached("state-limit")
        self.states += 1

    def transition(self):
        if self.transitions == self.max_transitions:
            raise _LimitReached("transition-limit")
        self.transitions += 1


@dataclass(frozen=True)
class _Summary:
    vectors: int = 1
    subsets: int = 1
    full: int = 0
    zero: int = 0
    witness: int = 0


def _product(left, right):
    """Conjoin independent assignments to disjoint pools."""
    return _Summary(
        left.vectors * right.vectors,
        left.subsets * right.subsets,
        left.full | right.full,
        left.zero | right.zero,
        left.witness | right.witness,
    )


def _merge(table, key, value, work):
    """Combine disjoint alternatives that reach the same exact totals."""
    previous = table.get(key)
    if previous is None:
        work.state()
        table[key] = value
    else:
        table[key] = _Summary(
            previous.vectors + value.vectors,
            previous.subsets + value.subsets,
            previous.full & value.full,
            previous.zero & value.zero,
            min(previous.witness, value.witness),
        )


def _axes(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def _bind(eligible, row_masks, category_masks):
    pools = []
    for category, mask in enumerate(category_masks):
        group = eligible & mask
        if not group:
            continue
        cells = [(0, group)]
        for j, row in enumerate(row_masks):
            refined = []
            for signature, labels in cells:
                absent, present = labels & ~row, labels & row
                if absent:
                    refined.append((signature, absent))
                if present:
                    refined.append((signature | (1 << j), present))
            cells = refined
        pools.extend((category, signature, labels) for signature, labels in sorted(cells))
    return tuple(pools)


def _components(pools, arity):
    parent = list(range(arity))

    def root(axis):
        while parent[axis] != axis:
            parent[axis] = parent[parent[axis]]
            axis = parent[axis]
        return axis

    for _, signature, _ in pools:
        if signature:
            axes = iter(_axes(signature))
            anchor = root(next(axes))
            for axis in axes:
                parent[root(axis)] = anchor
    groups = {}
    for j in range(arity):
        groups.setdefault(root(j), []).append(j)
    components = tuple(sorted(tuple(group) for group in groups.values()))
    owner = {axis: i for i, rows in enumerate(components) for axis in rows}
    owned = [[] for _ in components]
    slack = {}
    for i, (category, signature, _) in enumerate(pools):
        if signature:
            first = (signature & -signature).bit_length() - 1
            owned[owner[first]].append(i)
        else:
            slack[category] = i
    return components, owned, slack


def _choice(index, amount, capacity, stride, weight):
    return _Summary(
        subsets=weight,
        full=(1 << index) if amount == capacity else 0,
        zero=(1 << index) if amount == 0 else 0,
        witness=amount << (index * stride),
    )


def _admits(allowed, used, room):
    first = bisect_left(allowed, used)
    return first != len(allowed) and allowed[first] <= used + room


def _message(rows, owned, pools, allowed, quota, stride, work):
    """Eliminate a row component, retaining its exact category consumption."""
    local = {axis: i for i, axis in enumerate(rows)}
    limits = tuple(allowed[j] for j in rows)
    categories = len(quota)
    row_count = len(rows)
    pending = [0] * row_count
    cells = []
    order = sorted(owned, key=lambda i: (-pools[i][1].bit_count(), i))
    for index in order:
        category, signature, native = pools[index]
        cap = native.bit_count()
        axes = tuple(local[j] for j in _axes(signature))
        for j in axes:
            pending[j] += cap
        cells.append((index, category, cap, axes))

    states = {}
    _merge(states, (0,) * (categories + row_count), _Summary(), work)
    for index, category, cap, axes in cells:
        for j in axes:
            pending[j] -= cap
        options = {}
        after = {}
        for totals, value in states.items():
            most = min(cap, quota[category] - totals[category])
            for j in axes:
                most = min(most, limits[j][-1] - totals[categories + j])
            for amount in range(most + 1):
                work.transition()
                next_totals = list(totals)
                next_totals[category] += amount
                for j in axes:
                    next_totals[categories + j] += amount
                if not all(
                    _admits(domain, next_totals[categories + j], pending[j])
                    for j, domain in enumerate(limits)
                ):
                    continue
                if amount not in options:
                    options[amount] = _choice(index, amount, cap, stride, comb(cap, amount))
                _merge(after, tuple(next_totals), _product(value, options[amount]), work)
        states = after
        if not states:
            return {}

    message = {}
    for totals, value in states.items():
        work.transition()
        if all(totals[categories + j] in domain for j, domain in enumerate(limits)):
            _merge(message, totals[:categories], value, work)
    return message


def _compose(pools, components, owned, slack, allowed, quota, stride, work):
    joined = {}
    _merge(joined, (0,) * len(quota), _Summary(), work)
    for rows, cells in zip(components, owned, strict=True):
        message = _message(rows, cells, pools, allowed, quota, stride, work)
        after = {}
        for used, left in joined.items():
            for consumed, right in message.items():
                work.transition()
                totals = tuple(a + b for a, b in zip(used, consumed, strict=True))
                if all(value <= cap for value, cap in zip(totals, quota, strict=True)):
                    _merge(after, totals, _product(left, right), work)
        joined = after
        if not joined:
            return None

    final = {}
    for totals, value in joined.items():
        work.transition()
        for category, (used, target) in enumerate(zip(totals, quota, strict=True)):
            remaining = target - used
            index = slack.get(category)
            cap = 0 if index is None else pools[index][2].bit_count()
            if not 0 <= remaining <= cap:
                break
            if index is not None:
                value = _product(
                    value, _choice(index, remaining, cap, stride, comb(cap, remaining))
                )
        else:
            _merge(final, quota, value, work)
    return final.get(quota)


def _result(status, pools, components, work, reason=None):
    summary_count = 0 if status == "INFEASIBLE" else None
    return {
        "status": status,
        "occupancy_count": summary_count,
        "subset_count": summary_count,
        "occupancy_witness": None,
        "witness": None,
        "force": None,
        "drop": None,
        "pools": pools,
        "components": components,
        "states": work.states,
        "transitions": work.transitions,
        "reason": reason,
    }


def solve(fixed, eligible, rows, categories, *, width, max_arity, max_states, max_transitions):
    """Return counts and native implications for the represented original rows.

    Each row is a mask and a finite iterable of allowed absolute counts.
    Each category is a mask and an exact absolute quota. Category masks
    must partition the eligible sites and cannot double-count fixed sites.
    Fixed sites outside all category masks are allowed. Only EXACT yields
    a native witness and force/drop masks. The witness includes fixed sites.
    """
    values = (width, max_arity, max_states, max_transitions)
    if any(type(value) is not int or value < 0 for value in values):
        raise ValueError("Width and work limits must be nonnegative integers")

    def is_mask(value):
        return type(value) is int and value >= 0 and value.bit_length() <= width

    if not is_mask(fixed) or not is_mask(eligible) or fixed & eligible:
        raise ValueError("Fixed and eligible masks must be valid disjoint native labels")
    rows = tuple((mask, tuple(allowed)) for mask, allowed in rows)
    categories = tuple(categories)
    if any(
        not is_mask(mask) or any(type(total) is not int or total < 0 for total in allowed)
        for mask, allowed in rows
    ):
        raise ValueError("Original rows require native masks and nonnegative allowed counts")
    scoped = fixed | eligible
    covered = 0
    for mask, quota in categories:
        if not is_mask(mask) or type(quota) is not int or quota < 0 or covered & mask & scoped:
            raise ValueError("Original category masks cannot overlap on fixed or eligible sites")
        covered |= mask & scoped
    if eligible & ~covered:
        raise ValueError("Original categories must cover every eligible site")

    work = _Work(max_states, max_transitions)
    if len(rows) > max_arity:
        return _result("UNKNOWN", (), (), work, "arity-limit")
    pools = _bind(eligible, [mask for mask, _ in rows], [mask for mask, _ in categories])
    components, owned, slack = _components(pools, len(rows))
    quota = tuple(total - (fixed & mask).bit_count() for mask, total in categories)
    if any(
        not 0 <= q <= (eligible & mask).bit_count()
        for q, (mask, _) in zip(quota, categories, strict=True)
    ):
        return _result("INFEASIBLE", pools, components, work, "category-range")
    allowed = []
    for mask, domain in rows:
        hits, room = (fixed & mask).bit_count(), (eligible & mask).bit_count()
        allowed.append(
            tuple(sorted({value - hits for value in domain if hits <= value <= hits + room}))
        )
    if not all(allowed):
        return _result("INFEASIBLE", pools, components, work, "row-range")

    stride = max(1, width.bit_length())
    try:
        summary = _compose(pools, components, owned, slack, allowed, quota, stride, work)
    except _LimitReached as exc:
        return _result("UNKNOWN", pools, components, work, str(exc))
    if summary is None:
        return _result("INFEASIBLE", pools, components, work, "empty-domain")

    result = _result("EXACT", pools, components, work)
    occupancies = tuple(
        summary.witness >> (i * stride) & ((1 << stride) - 1) for i in range(len(pools))
    )
    witness = fixed
    for (_, _, pool), count in zip(pools, occupancies, strict=True):
        for _ in range(count):
            first = pool & -pool
            witness |= first
            pool ^= first
    force = sum(pools[i][2] for i in _axes(summary.full))
    drop = sum(pools[i][2] for i in _axes(summary.zero))
    if (
        force & drop
        or force & ~witness
        or drop & witness
        or any((witness & mask).bit_count() not in domain for mask, domain in rows)
        or any((witness & mask).bit_count() != amount for mask, amount in categories)
    ):
        raise AssertionError("Native answer failed reconstruction from exact occupancy summary")
    result.update(
        occupancy_count=summary.vectors,
        subset_count=summary.subsets,
        occupancy_witness=occupancies,
        witness=witness,
        force=force,
        drop=drop,
    )
    return result
