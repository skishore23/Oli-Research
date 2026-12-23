"""Run python3 .github/library.py to refresh LEAN.md and the static GitHub Pages library.
Use --check to verify generated files and --test-lean to test each example after building formal/. Update NOTES when a reviewed claim is added.
"""
import argparse
import json
import subprocess
from html import escape
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO = "https://github.com/skishore23/Oli-Research"
BASE = "https://skishore23.github.io/Oli-Research/"
NOTES = {
    "graph-minor-pair-entropy": ("Entropy", "One edge changes the answer", "For finite simple graphs, the projected Shannon constraints describe the closure of vertex and edge entropies exactly when there is no K₅, W₅ or Prism⁺ minor. Adding the diagonal 0–4 to the triangular prism exposes a violation of one unit."),
    "chronological-replay-memory": ("Memory", "When does replay need a fourth state?", "At amplitude 2/7, two reflections followed by a half-turn need three states. Put the half-turn between them and matching the entire joint law requires four. The decision rule covers every finite schedule for amplitudes in (0, 1/2]."),
    "latin-witness-capacity": ("Combinatorics", "Seven productive queries or eight?", "In a complete Latin square of order at least three, the maximum is seven if the square can be relabeled as an abelian group table and eight otherwise. Each cell goes to the first query that accepts it."),
    "simplicial-marginal-entropy": ("Entropy", "When observers report larger groups", "For finite downward-closed observation families, five forbidden simplicial minors characterize equality between projected Shannon polymatroids and the closure of achievable entropies. A filled triangle on a four-wheel can change the answer."),
    "chordal-pair-entropy": ("Entropy", "Two obstructions in chordal graphs", "On finite chordal graphs, projected Shannon constraints describe the closure of pairwise and individual entropies exactly when neither K₅ nor H₆ occurs as an induced subgraph."),
    "cech-cohomology-stabilization": ("Contextuality", "When can the iterated Čech test stop?", "With m contexts over a nontrivial commutative ring, the strong test and the local test under the IsLC hypothesis stabilize by depth m − 1. Cycles attain the bound for m ≥ 3."),
    "cech-cohomology-descent": ("Contextuality", "Which graph scenarios are complete?", "Among connected finite simple graphs, precisely trees and simple cycles are complete for the iterated Čech test in the study. A diamond example with three outcomes escapes detection at every depth."),
    "alon-jaeger-tarsi-uniform": ("Combinatorics", "Avoiding forbidden coordinates", "For primes p ≥ 5 and dimensions n ≤ 7 · 2^(p − 4) − 2, every invertible matrix over the prime field admits a vector avoiding prescribed coordinates both before and after multiplication. This covers dimension 54 over the field of seven elements."),
    "rota-copaving": ("Combinatorics", "Rearranging disjoint bases", "In a finite co-paving matroid of rank n, arrange n disjoint bases into rows so that every column is a basis. Yan-cheng Lin’s earlier theorem also permits overlapping bases. This is a counting proof of the disjoint case."),
    "odd-folded-cube-uniform": ("Storage", "An upper bound across odd dimensions", "The bound applies to odd folded cubes of dimension at least three. In dimension eleven it gives 572 units, compared with the 638-unit vertex-cover bound. See the subsequent resolution for later work."),
    "folded-cube-storage": ("Storage", "Ten units on sixteen vertices", "On the folded 5-cube, every vertex can recover its symbol from five neighbors. The Shannon upper bound is ten when each vertex stores at most one unit. A known binary code attains it."),
    "recovery-entropy-certificates": ("Storage", "Bounding storage with overlapping sets", "One submodular inequality combines overlapping recovery sets. On the folded 5-cube, a nine-unit set and one additional unit suffice to bound total entropy by ten."),
    "two-assigned-ring-repair": ("Optimization", "Repairing two rings of stations", "Swapping successors turns one eight-station cycle into two assigned rings. Grouped labels AAAABBBB need one swap, while alternating labels ABABABAB need five. The theorem gives feasibility and joint optimality under protected slots."),
    "finite-shared-state-replay": ("Memory", "Two readers sharing limited memory", "Two readers share a finite state and use independent random tapes. The result gives the best total variation error for reproducing two identical copies of a uniform label under the stated state budget."),
    "passive-force-calibration": ("Optimization", "How many probes identify a resistance?", "With the clamp readings in this model, n − 1 released force probes are necessary in the deterministic worst case and sufficient in dimension n ≥ 1. Two four-coordinate devices agree until the third probe."),
    "phase-quotient-obstruction": ("Optimization", "Merging phase states without creating paths", "Label the extra edges created by each identification. Reachability is preserved exactly when every obstruction contains a disabled label. The conclusion applies to the specified identification model."),
    "structural-rounding": ("Optimization", "Sharing a repair decision across pivots", "When two pivots share an owner, both use the same deletion decision. A common random threshold gives sharp 4/3 rounding for the rational relaxation in the study."),
    "symmetric-parity-fiber": ("Combinatorics", "Changing coordinates without changing rank", "An invertible change of coordinates expresses the binary rank of the symmetric full-parity matrix as the rank of a diagonal-fiber matrix at every dimension."),
    "native-five-halves-obstruction": ("Combinatorics", "A limit on circular encodings", "For the sum-deletion graph in dimension n ≥ 2, n circular targets of ratio at most 5/2 cannot encode the allowed words with the required separation if one target has strictly smaller ratio."),
}
LATIN = """example (n : Nat) (L : LatinSpec.Square n) (hn : 3 ≤ n)
    (h : LatinSpec.AbelianIsotope L) : LatinSpec.ExactCapacity L 7 :=
  (latinCapacity n L hn).1 h"""
EXTRA = {
    "latin-witness-capacity": LATIN,
    "chronological-replay-memory": """open ChronologicalReplay.Depth
#eval requiredWidth (.cons .H (.cons .H (.cons .A .nil)))
#eval requiredWidth (.cons .H (.cons .A (.cons .H .nil)))""",
    "chordal-pair-entropy": "#check ChordalPairEntropy.not_eq_of_hasInducedK5",
    "graph-minor-pair-entropy": """example (n : Nat) (G : SimpleGraph (Fin n)) :=
  GraphMinorPairEntropy.result n G""",
}


def records():
    claims = json.loads((ROOT / 'formal/claims.json').read_text())
    by_slug = {Path(c['study']).parent.name: c for c in claims}
    if set(by_slug) != set(NOTES) or len(by_slug) != len(claims):
        raise ValueError("Reconcile library notes with formal/claims.json")
    entries = (ROOT / 'results.bib').read_text().strip().split('\n\n')
    for slug, (topic, heading, note) in NOTES.items():
        c = by_slug[slug]
        bib, = [entry for entry in entries if '/' + c['study'] + '}' in entry]
        module = '.'.join(Path(c['proof']).relative_to('formal').with_suffix('').parts)
        snippet = f"import {module}\n\n#check {c['theorem']}\nexample : {c['statement']} := {c['theorem']}"
        if slug in EXTRA:
            snippet += '\n\n' + EXTRA[slug]
        yield dict(c, topic=topic, heading=heading, note=note, slug=slug, module=module,
                   snippet=snippet, bib=bib, key=bib.split('{', 1)[1].split(',')[0])


def index(rows):
    md = """# Use a result in Lean 4

[Search the library](https://skishore23.github.io/Oli-Research/) · [Formal catalog](formal/README.md) · [External uses](REUSE.md) · [Cite a result](CITING.md)

## First example

For an abelian group table of order at least three, the maximum number of productive queries is seven. The final line below applies the forward case of the [Latin-square theorem](studies/latin-witness-capacity/README.md).

With [Elan](https://github.com/leanprover/elan) and Git installed, run this in a fresh directory. Lake uses the pinned Lean toolchain and mathlib revision. The first cache download can be large.

```sh
git clone https://github.com/skishore23/Oli-Research.git
cd Oli-Research/formal
lake exe cache get
lake build Publication.LatinProof
lake env lean --stdin <<'LEAN'
import Publication.LatinProof

""" + LATIN + """
LEAN
```

## Choose a proof

From `formal/`, build the module given below. Paste the Lean block into a fresh file in that directory and run `lake env lean Example.lean` with your filename. Each block checks the declaration against the named statement. Open the specification for its hypotheses. To reproduce the full publication checks, follow the [publication guide](formal/CONTRIBUTING.md).

"""
    for row in rows:
        md += f"- [{row['heading']}](#{row['slug']}) · {row['topic']}\n"
    for r in rows:
        md += """
<a id="{slug}"></a>

### {heading}

{note}

[Study]({study}) · [Specification]({spec}) · [Proof]({proof}) · [BibTeX]({base}{slug}/#cite)

```sh
lake build {module}
```

```lean
{snippet}
```
""".format(**r, base=BASE)
    return md


def page(title, description, body, path=""):
    root = "../" if path else "./"
    url = BASE + path
    title = escape(title) + " · Oli Research"
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title}</title>
<meta name="description" content="{escape(description)}">
<link rel="canonical" href="{url}">
<meta property="og:title" content="{title}">
<meta property="og:description" content="{escape(description)}">
<meta property="og:url" content="{url}">
<link rel="stylesheet" href="{root}style.css">
<script defer src="{root}library.js"></script>
</head>
<body>
<header><a class="brand" href="{root}"><span aria-hidden="true">∴</span> Oli Research</a>
<nav><a href="{root}#library">Library</a><a href="{REPO}/blob/main/REUSE.md">External uses</a><a href="{REPO}">GitHub ↗</a></nav></header>
<main>
{body}
</main>
<footer><p>Oli is an AI-assisted mathematics project. Lean checks the formal proofs. Scope audits are automated AI assessments. Human peer review and priority remain open unless documented.</p>
<nav><a href="{REPO}/blob/main/formal/CONTRIBUTING.md">Verification</a><a href="{REPO}/blob/main/CITING.md">Citation guide</a><a href="{REPO}/blob/main/archive/README.md">Corrections</a><a href="{REPO}/issues">Report an issue</a></nav></footer>
</body>
</html>
"""


def home(rows):
    body = f"""<section class="feature">
<div><div class="label">Worked example &nbsp; / &nbsp; Information theory</div>
<h1>What changes with one more edge?</h1>
<p>Six observers report how much information they hold, alone and in pairs. On a triangular prism, every report that passes the Shannon constraints can be approximated by real data. Add one diagonal and some impossible reports pass the same checks.</p>
<a class="more" href="graph-minor-pair-entropy/">Explore the theorem →</a></div>
<img src="prism.svg" width="700" height="256" alt="Two triangular prisms. Adding the orange edge from vertex 0 to 4 increases the number of observed pairs from nine to ten.">
</section>
<section id="library">
<h2>Theorem library</h2>
<p>Find a proof, try its Lean 4 example or cite the study. <a href="{REPO}/blob/main/LEAN.md#first-example">First time using Lean?</a></p>
<form role="search" hidden>
<label>Search<input type="search" placeholder="Topic, theorem or Lean name" autocomplete="off"></label>
<label>Subject<select><option value="">All subjects</option>"""
    for topic in sorted({r['topic'] for r in rows}):
        body += f'<option>{topic}</option>'
    body += f"""</select></label>
</form>
<div class="tally" role="status">{len(rows)} results</div>
<ol>"""
    for r in rows:
        terms = escape(" ".join([r[k] for k in ("slug", "title", "module", "theorem", "key", "statement", "note")]))
        body += f"""
<li data-topic="{r['topic']}" data-terms="{terms}"><a href="{r['slug']}/">
<span class="label">{r['topic']}</span><span><strong>{escape(r['heading'])}</strong>
<small>{escape(r['title'])}</small></span><span aria-hidden="true">↗</span></a></li>"""
    body += f"""</ol></section>
<aside><h2>Beyond the library</h2>
<p><a href="{REPO}/tree/main/studies">All studies</a> · <a href="{REPO}/tree/main/conjectures">Open questions and dossiers</a> · <a href="{REPO}/tree/main/contributions">Library contributions</a></p></aside>"""
    return page("Theorem library", "Search Lean 4 proofs from Oli Project by topic or declaration. Read worked examples, reproduce a theorem and find its BibTeX entry.", body)


def block(text, label):
    return f'<div class="block"><button hidden type="button" aria-label="Copy {label}">Copy</button><pre><code>{escape(text)}</code></pre></div>'


def detail(r):
    slug = r['slug']
    body = f"""<article>
<a href="../#library">← All theorems</a>
<div class="label">{r['topic']} &nbsp; / &nbsp; Lean 4</div>
<h1>{escape(r['heading'])}</h1>
<p class="intro">{escape(r['note'])}</p>"""
    if slug == 'graph-minor-pair-entropy':
        body += """<figure><img src="../prism.svg" width="700" height="256" alt="Two prisms, with an extra diagonal between vertices 0 and 4 on the right.">
<figcaption>Each edge records one pair’s joint entropy. With the diagonal, a report that extends to a Shannon polymatroid gives −1 for a quantity that must be at least zero for every finite distribution.</figcaption></figure>"""
    if slug.startswith('cech-'):
        body += f'<p>David Marx’s NOTE-253 gives an earlier all-depth argument. <a href="{REPO}/blob/main/CITING.md#earlier-work-on-the-iterated-test">Attribution correction and scope</a></p>'
    if slug == 'odd-folded-cube-uniform':
        body += f'<p><a href="{REPO}/blob/main/conjectures/odd-folded-cube-storage/README.md">Subsequent resolution</a></p>'
    if slug == 'chordal-pair-entropy':
        body += f'<p><a href="{REPO}/blob/main/REUSE.md#adapted-proofs-and-tests">How CSLib Frontier adapted the entropy argument</a></p>'
    command = f"""lake build {r['module']} && lake env lean --stdin <<'LEAN'
{r['snippet']}
LEAN"""
    body += f"""<h2>Read the result</h2>
<p><a href="{REPO}/blob/main/{r['study']}">{escape(r['title'])} ↗</a></p>
<nav><a href="{REPO}/blob/main/{r['spec']}">Exact statement</a>
<a href="{REPO}/blob/main/{r['proof']}">Proof source</a>
<a href="{REPO}/blob/main/{r['review']}">Automated audit</a></nav>
<h2>Use in Lean</h2>
<p>From <code>formal/</code> in the <a href="{REPO}/blob/main/LEAN.md#first-example">prepared checkout</a>, run this command to build the proof and check the example.</p>
{block(command, "shell command")}
<h2 id="cite">Cite this study</h2>
<p>This entry cites a fixed revision. If you used another version, update the revision and URL. <a href="{REPO}/blob/main/CITING.md">Check attribution</a></p>
{block(r['bib'], "BibTeX")}
</article>"""
    return page(r['title'], r['note'], body, slug + '/')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--test-lean', action='store_true')
    args = parser.parse_args()
    check = args.check
    rows = list(records())
    if args.test_lean:
        for r in rows:
            subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', '--stdin'],
                           input=r['snippet'] + '\n', text=True, cwd=ROOT / 'formal', check=True)
    paths = [''] + [r['slug'] + '/' for r in rows]
    files = {'LEAN.md': index(rows), 'docs/index.html': home(rows)}
    files.update({f"docs/{r['slug']}/index.html": detail(r) for r in rows})
    urls = ''.join(f'<url><loc>{BASE}{path}</loc></url>\n' for path in paths)
    files['docs/sitemap.xml'] = '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n' + urls + '</urlset>\n'
    for name, text in files.items():
        p = ROOT / name
        if check:
            if not p.is_file() or p.read_text() != text:
                raise SystemExit(f"Regenerate {name} with python3 .github/library.py")
        else:
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text)
    print(f"{len(rows)} results, {len(paths)} pages")


if __name__ == "__main__":
    main()
