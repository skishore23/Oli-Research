# Conjecture: cubic relative distance at weight 30

**Open question.** The cubic minimum outside the complete minimum span is either **30 or 32**. The reviewed computation excludes weights 24, 26 and 28, and an explicit original weight-32 witness supplies the upper bound. The ordinary cubic CSS code has parameters `[[1024,96,16]]`.

## Worked example

At a saved weight-24 state, both the grouped operator and its lower-order control see the same fixed sites, eligible sites and remaining quotas. The quotas leave eight near slots and six outside slots. Original checks 167, 247 and 327 need two, three and three additional hits. Each eligible label hits at most one of the three checks, and the only eligible near labels that hit any of them are **56 and 604**. The six outside slots can supply at most six of the eight required hits. Both near labels are therefore forced, and every outside slot must hit one of the three checks. This excludes **796** outside labels.

The exact joined count has one feasible pool occupancy and 18,767,417,628,960 labelled selections. The independent control checks all 26 single checks and all 325 pairs in the registered family. None forces or excludes a label. The replay exhibits one concrete failure of the lower-order rules on the original coordinate system. [Labelled input](example.json) · [Replay](check_example.py)

The reusable operator pools eligible labels by joint row-incidence signature and quota category. Every original selection induces an integer occupancy vector. Conversely, any feasible occupancy vector lifts by choosing the specified number of original labels from each pool. Binomial factors count those choices. A pool that is always full forces each of its labels. A pool that is always empty excludes each label. The producer factors the row constraints and joins exact quota messages. The verifier uses a separate global recurrence over the same literal input. [Operator](compose.py) · [Independent verifier](verify_operator.py)

## Original distance question

Over the binary field, let `H` have the original check rows, `K = ker(H)`, and `B = row(H)`. Let `T` be the span of `B` and all weight-16 minimum logical supports. The target is the minimum weight in `K \ T`. The ordinary distance uses `K \ B`. The supplied rows have rank 464, and the supplied minimum catalogue extends that rank to 504. The all-ones word is in `B`, so all cycles have even weight. The supplied weight-32 cycle has odd intersection with a separator that is orthogonal to every original row and every catalogue support. [Original rows](checks.txt) · [Minimum support catalogue](minimum-supports.txt) · [Witnesses](example.json)

## Reviewed computational coverage

The shell search starts from a previously verified relative lower bound of 24. The original weight-24 search exhausted its remaining 133 marked roots in 14,484,296 independently checked records. The earlier class certificates complete that shell. Subsequent internal replays close the weight-26 and weight-28 shells. At weight 30, adding an original weight-16 row with at least nine common sites would produce a shorter cycle in the same relative problem. Thus every remaining candidate has maximum even check intersection two, four, six or eight.

| Maximum intersection at weight 30 | Status | Checked coverage |
| --- | --- | --- |
| 2 | Excluded | The occupied degree-eight reduction covers all 1,177 matching orbits. |
| **4** | **Open** | **152 of 247** original roots exhausted. **95 remain open**, with 93 checked prefixes and two awaiting initial replay. |
| 6 | Excluded | All 504 original rooted cases exhausted. |
| 8 | Excluded | All 616 original rooted cases covered by independent replay and whole-mark proofs. |

The maximum-four checkpoint has 3,745 ordered states, including the two roots awaiting initial replay. It also records 72 produced packets whose proof tapes await replay. No verified weight-30 witness appears in the checkpoint. The ledger lists every open root ID and pins the internal receipts and source revision. [Open-root ledger and provenance](coverage.json)

## Recursive use and matched cost

The occupancy representation supplied a subsequent exact syndrome calculation that decided all 48 eligible labels in a separate cubic example. A second executable rule uses disjoint odd rows. An eligible hit may displace a higher-scoring site, and disjoint eligible sets make the required replacement losses additive. A branch closes when their sum exceeds its score slack. This rule applies to parity-constrained support searches when the literal row demands, remaining quotas and disjointness are checked.

The matched comparison required both engines to exhaust the same original cubic root. Both retained the same singleton, replacement-aware and strict pair deductions. The larger-group arm used 200,937 verified records and 2.797 seconds of producer plus verifier CPU. The shared-pair arm used 491,991 records and 4.696 seconds. This measurement covers one root. Separate four-row occupancy checks on the original all-once and Golay constructions excluded 952 and 1,928 labels respectively, after all proper row subsets were quiet.

## Public replay

Run with Python 3.10 or later from the repository root.

```sh
python3 -B conjectures/cubic-relative-distance/check_example.py
```

The public replay checks the original rows, binary ranks and parity, a weight-16 ordinary logical, the weight-32 relative witness, and the three-row example and all lower-order controls. It also checks the consistency of the published open-root ledger. The complete shell proof tapes and the internal review are retained in the research repository. The distance exclusions are reported here as internally reviewed computational results. The Lean catalog contains separately admitted formal claims.
