"""Replay the published labelled composition and cubic witness checks."""

import json
from collections import Counter
from itertools import combinations
from pathlib import Path

from compose import solve
from verify_operator import labels, require, verify_result

HERE = Path(__file__).resolve().parent
LIMITS = {"max_arity": 3, "max_states": 250_000, "max_transitions": 2_000_000}


def word(sites, width):
    require(
        len(sites) == len(set(sites)) and all(type(i) is int and 0 <= i < width for i in sites),
        "invalid original labels",
    )
    return sum(1 << i for i in sites)


def table(name, width):
    return [
        word([int(site) for site in line.split()], width)
        for line in (HERE / name).read_text().splitlines()
    ]


def rank(words):
    basis = {}
    for vector in words:
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = vector
                break
            vector ^= basis[pivot]
    return len(basis)


def check_witnesses(data, rows, minima):
    width = data["site_count"]
    span = rows + minima
    require(width == 1024 and len(set(rows)) == len(rows) == 1024, "original rows changed")
    require(len(set(minima)) == len(minima) == 1216, "minimum support list changed")
    require(all(x.bit_count() == 16 for x in span), "incorrect original word weight")
    require(rank(rows) == rank(rows + [(1 << width) - 1]) == 464, "rank or even parity changed")
    require(rank(span) == 504, "the relative span changed")
    require(all(not (r & x).bit_count() % 2 for r in rows for x in span), "cycle parity changed")

    ordinary = word(data["ordinary_logical"], width)
    upper = data["relative_witness"]
    relative = word(upper["physical_support"], width)
    separator = word(upper["odd_separator_labels"], width)
    require(ordinary in minima and rank(rows + [ordinary]) == 465, "invalid ordinary witness")
    require(relative.bit_count() == 32, "incorrect relative witness weight")
    require(all(not (r & relative).bit_count() % 2 for r in rows), "nonzero witness syndrome")
    require(all(not (x & separator).bit_count() % 2 for x in span), "separator fails on the span")
    require((relative & separator).bit_count() % 2 == 1, "separator misses the relative witness")


def check_composition(data, rows):
    fixture = data["fixture"]
    args = int(fixture["fixed"], 16), int(fixture["eligible"], 16)
    categories = [(int(mask, 16), quota) for mask, quota in fixture["categories"]]
    registered = {i: (rows[i], allowed) for i, allowed in fixture["registered_rows"]}
    require(len(registered) == 26, "lower-order control family changed")

    def checked(ids):
        constraints = [registered[i] for i in ids]
        result = solve(*args, constraints, categories, width=data["site_count"], **LIMITS)
        audit = verify_result(
            *args, constraints, categories, result, width=data["site_count"],
            expected_status="EXACT", **LIMITS,
        )
        require(audit["verification_status"] == "VERIFIED_EXACT_LITERAL_DOMAIN", "incomplete audit")
        return result

    for arity in (1, 2):
        for ids in combinations(registered, arity):
            result = checked(ids)
            require(result["force"] == result["drop"] == 0, "lower-order control made a deduction")
    ids = fixture["joined_rows"]
    result = checked(ids)
    row_union = rows[ids[0]] | rows[ids[1]] | rows[ids[2]]
    outside = categories[1][0]
    require(list(labels(result["force"])) == fixture["forced_labels"], "force differs")
    require(result["drop"] == (args[1] & outside & ~row_union), "outside exclusion differs")
    require(result["drop"].bit_count() == fixture["excluded_count"], "exclusion count differs")
    require(result["occupancy_count"] == 1, "occupancy is not unique")
    require(result["subset_count"] == fixture["labelled_subset_count"], "labelled count differs")


def check_coverage():
    data = json.loads((HERE / "coverage.json").read_text())
    pending = data["cap30_maximum_four_open_roots"]
    require(len({row["id"] for row in pending}) == len(pending) == 95, "open scope count changed")
    require(
        Counter(row["status"] for row in pending)
        == {"CHECKED_PREFIX_OPEN": 93, "AWAITING_INITIAL_REPLAY": 2},
        "open dispositions changed",
    )
    require(sum(row["retained_ordered_states"] for row in pending) == 3745, "state count changed")
    require(sum(row["next_packet_bound_and_unreplayed"] for row in pending) == 72,
            "unreplayed packet count changed")
    require(data["cap30_dispositions"] == {"2": "EXCLUDED", "4": "OPEN", "6": "EXCLUDED", "8": "EXCLUDED"},
            "weight-30 class dispositions changed")
    require(data["cap30_maximum_four_closed_roots"] + len(pending)
            == data["cap30_maximum_four_registered_roots"] == 247, "scope total changed")
    require(data["relative_interval"] == [30, 32], "relative interval changed")


if __name__ == "__main__":
    data = json.loads((HERE / "example.json").read_text())
    rows = table("checks.txt", data["site_count"])
    minima = table("minimum-supports.txt", data["site_count"])
    check_witnesses(data, rows, minima)
    check_composition(data, rows)
    check_coverage()
    print("Verified the labelled triple, 351 lower-order controls, ranks, parity and both witnesses.")
    print("The published coverage ledger is consistent. Weight 30 remains open.")
