"""Oli Project: test the regular burning bounds on C9 and C9[K2]. Python 3.10+."""

import argparse
import hashlib
import json
from itertools import combinations, product
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check_catalog(path):
    """Match exact statements at JanPastorek/AutoGraphForge 4d1a8afc."""
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() ==
            "48d6e8af0c37d76926fb69fa71b4f07bed9f1243baae2a945a599e388e7e04e1",
            "expected unmodified results/cegis_results.json at 4d1a8afc")
    prefix = "(((nontrivial) ∧ (connected)) ∧ (regular)) ⇒ "
    targets = {
        "7750676e": "burning_number ≤ (((1/2) · slater) + 2)",
        "e959b0ee": "((2 · burning_number) + -4) ≤ slater",
        "196d1704": "((2 · burning_number) + -4) ≤ residue",
    }
    for row in json.loads(data)["conjectures"]:
        if row["id"] in targets:
            expected = prefix + targets.pop(row["id"])
            require(row["statement"] == expected and row["status"] == "proposed", row["id"])
    require(not targets, "missing catalogue entry")
    print("Three proposed entries matched, including one restatement.")


def ring(width):
    """Use consecutive labels in each fiber of the lexicographic product."""
    adj = [set() for _ in range(9 * width)]
    for u, v in combinations(range(len(adj)), 2):
        if (v // width - u // width) % 9 in (0, 1, 8):
            adj[u].add(v)
            adj[v].add(u)
    return adj


def balls(adj, start):
    dist = {start: 0}
    queue = [start]
    for v in queue:
        for w in adj[v]:
            if w not in dist:
                dist[w] = dist[v] + 1
                queue.append(w)
    require(len(dist) == len(adj), "disconnected")
    return [sum(1 << v for v, d in dist.items() if d <= r) for r in range(3)]


def cover(adj, steps):
    """Relax legality and permit repeated centers. Failure still rules out a burn."""
    masks = [balls(adj, v) for v in range(len(adj))]
    choices = [[m[r] for m in masks] for r in reversed(range(steps))]
    best = 0
    for selected in product(*choices):
        union = 0
        for mask in selected:
            union |= mask
        best = max(best, union.bit_count())
    return best


def ignite(adj, schedule):
    burning = set()
    for v in schedule:
        require(v in range(len(adj)) and v not in burning, "illegal ignition")
        spread = {w for u in burning for w in adj[u]}
        burning |= spread | {v}
    return len(burning)


def degrees(adj):
    ds = sorted(map(len, adj), reverse=True)
    require(len(ds) > 1 and ds[0] == ds[-1], "expected nontrivial regular graph")
    slater = next(k for k in range(1, len(ds) + 1) if k + sum(ds[:k]) >= len(ds))
    while ds and ds[0]:
        largest = ds.pop(0)
        require(largest <= len(ds), "invalid degree sequence")
        for i in range(largest):
            ds[i] -= 1
        ds.sort(reverse=True)
        require(ds[-1] >= 0, "negative residual degree")
    return slater, len(ds)


def compare_library(adj, width, expected):
    import graphcalc.graphs as gc
    import networkx as nx
    import pulp

    g = nx.lexicographic_product(nx.cycle_graph(9), nx.complete_graph(width))
    g = nx.relabel_nodes(g, {(i, j): width * i + j for i, j in g})
    require(all(set(g[v]) == nbrs for v, nbrs in enumerate(adj)), "graph mismatch")
    require(gc.nontrivial(g) and gc.connected(g) and gc.regular(g), "class mismatch")
    code = nx.to_graph6_bytes(g, header=False).strip()
    copy = nx.from_graph6_bytes(code)
    require(nx.utils.graphs_equal(g, copy), "graph6 mismatch")
    solver = pulp.PULP_CBC_CMD(msg=False, threads=1)
    values = (gc.burning_number(g, solver=solver), gc.slater(g), gc.residue(g))
    require(values == expected, f"library mismatch: {values}")
    print(f"graph6 {code.decode()}  GraphCalc (b, Slater, residue) = {values}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", type=Path)
    parser.add_argument("--graphcalc", action="store_true")
    args = parser.parse_args()
    if args.catalog:
        check_catalog(args.catalog)
    for width, schedule, best in [(1, [0, 4, 6], 4), (2, [0, 4, 8, 12], 17)]:
        adj = ring(width)
        n, b = len(adj), len(schedule)
        slater, residue = degrees(adj)
        require(len(adj[0]) == 3 * width - 1 and slater == residue == 3, "degrees")
        require(cover(adj, b - 1) == best < n, "lower certificate")
        require(ignite(adj, schedule) == n, "upper certificate")
        require((2 * b - 4 > slater) == (2 * b - 4 > residue) == (width == 2), "bounds")
        print(f"n={n}, d={len(adj[0])}, best in {b-1} rounds={best}/{n}, "
              f"b={b}, Slater={slater}, residue={residue}")
        if args.graphcalc:
            compare_library(adj, width, (b, slater, residue))
    adj[0].remove(1)
    adj[1].remove(0)
    for test, reason in [(lambda: degrees(adj), "expected nontrivial regular graph"),
                         (lambda: ignite(ring(2), [0, 0, 8, 12]), "illegal ignition")]:
        try:
            test()
        except ValueError as err:
            require(str(err) == reason, "unexpected rejection")
        else:
            raise ValueError("invalid control accepted")
    print("Rejected edge deletion and repeated ignition.")


if __name__ == "__main__":
    main()
