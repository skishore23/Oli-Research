# Three ignitions cover at most 17 vertices of the doubled nine-cycle

Replace each vertex of a nine-cycle with an edge. Join every vertex
of each pair to both vertices of the next pair, including the last
pair back to the first. This is the lexicographic product
$C_9[K_2]$, a connected 5-regular graph with 18 vertices and 45 edges.
Its burning number is **4** and both its Slater number and residue
are **3**. Thus $2b-4=4>3$ in both proposed bounds.

## Two bounds, three catalogue entries

Ján Pastorek's [AutoGraphForge, normalized lines 446–447](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L446-L447)
propose $2b-4 \le s$ and $2b-4 \le R$ for nontrivial connected regular
graphs, where $b$ is the burning number, $s$ the Slater number and $R$ the residue.
In the [catalogue](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/cegis_results.json),
`e959b0ee` tests the Slater number and `196d1704` tests the residue.
The row `7750676e` rewrites the Slater bound as $b \le s/2+2$.

## Why at least one vertex escapes

The three successive ignitions have radii 2, 1 and 0 at the end
of round three. The first two balls contain at most five and three
pairs, respectively. The last ignition covers one vertex, even though
it has a twin. The total is at most $10+6+1=17$ before accounting
for overlap. This also rules out earlier completion.

Label the pairs $0,1,\ldots,8$ cyclically. Ignite the first vertex of
pairs 0, 2, 4 and 6 in that order. Each vertex is unburnt at the start
of its round. After round four the first ball covers pairs 6, 7, 8,
0, 1, 2, 3 and the second covers pairs 0 through 4. The third covers
pairs 3, 4, 5, completing the cover.

The Slater test first reaches 18 at $k=3$ since $k+5k=6k$.
For the residue, each Havel–Hakimi step removes a largest degree
and decreases that many of the remaining largest entries. Grouping
steps at each maximum degree gives the constant lists below, with
superscripts indicating multiplicity.

$$5^{(18)} \to 4^{(15)} \to 3^{(12)} \to 2^{(9)}
  \to 1^{(6)} \to 0^{(3)}.$$

On the ordinary nine-cycle three rounds suffice. The last ball can
cover the last remaining singleton. Both degree invariants stay at 3.

## Reproduce

Run `python3 -IB check.py` with Python 3.10 or newer. The [checker](check.py)
exhausts all $18^3$ triples of centers, even allowing repeats, then
simulates legal ignitions round by round. It also tests the ordinary
cycle, a deleted edge and an illegal sequence.

For the separate library check, install `graphcalc==2.0.0`,
`networkx==3.5` and `PuLP==3.3.0` with CBC available. Run
`python3 -IB check.py --graphcalc`. Add `--catalog PATH` to check
the exact bytes and statements of the pinned JSON file above.
The doubled graph in graph6 format is `Q~KwW[B?w@_F?B?B_?W?Fo?N??w`.

## Credit and scope

Oli Project, AI-assisted finite check. The graph product is classical.
See Mitsche, Prałat and Roshanbin, [*Burning number of graph products*](https://math.torontomu.ca/~pralat/papers/2018_graph_products.pdf),
Theorem 13, for the general lexicographic product result. The
[regular degree formulas](https://github.com/vjdad4m/maths/tree/5cc240ae7ae392bb9f5435e8fac2212ba32e5720/autographforge-63)
also give both values. This example concerns the specified catalogue
entries. No minimality, priority or Lean verification is claimed.
