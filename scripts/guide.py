"""Regenerate a network-free guide. Check imports, reports and relative links."""
from html import escape as esc
from html.parser import HTMLParser
from pathlib import Path
import re
from urllib.parse import urlsplit, unquote
from audit import ROOT, FILES, RESULTS
from check_consumer import FILES as EXAMPLES, BASE
from check_claim import FILES as REVIEW
from check_supplement import FILES as EXTRA

DOC = ROOT / 'docs'
NAV = {'index': 'Overview', 'theorems': 'Results', 'examples': 'Examples',
       'imports': 'Imports', 'reproduce': 'Verification'}
PATHS = {'.'.join(p.with_suffix('').parts): p for p in FILES}
PATHS.update({'.'.join(p.relative_to(BASE).with_suffix('').parts): p for p in EXAMPLES})
PATHS.update({p.stem: p for p in REVIEW + EXTRA})
FREE = 'Curve.Core Curve Pause Alignment Radius Chart DomainRadius Measure Restriction Transfer Conditioning MarkedProduct'.split()


def require(ok, detail):
    if not ok:
        raise SystemExit(str(detail))


def inventory():
    edges, lengths = {}, {}
    for name, path in PATHS.items():
        source = (ROOT / path).read_text()
        lengths[name] = len(source.splitlines())
        require(source.startswith('module\n') and lengths[name] <= 10000, path)
        imports = re.findall(r'^(?:(?:public|meta|all) )*import\s+(\S+)', source, re.M)
        edges[name] = [m for m in imports if not m.startswith('Mathlib.')]
        require(imports and set(edges[name]) <= set(PATHS), (path, imports))
    def closure(name, active=()):
        require(name not in active, ('cycle', name))
        return {name}.union(*(closure(k, (*active, name)) for k in edges[name]))
    core = {n for n in PATHS if n == 'SLE' or n.startswith('SLE.')}
    require(closure('SLE') == core, 'Unreachable library module')
    require(closure('Tests') | core == set(list(PATHS)[:len(FILES)]), 'Unreachable test')
    for m in ['SLE.' + s for s in FREE] + ['Profile.Polygon', 'Challenge', 'Solution', 'Brackets']:
        require(all(not k.startswith('SLE.Internal.') for k in closure(m)), m)
    require(closure('Challenge') == {'Challenge'}, 'Statement imports project code')
    report = [f'{len(core)} library modules, {len(FILES)-len(core)} test modules, '
              f'{len(EXAMPLES)} consumer modules, {len(REVIEW)} review modules and {len(EXTRA)} supplements.',
              'Local source imports only. Closure counts include the module itself.',
              'Checked that no internal module is reachable from the following modules:',
              ' '.join(FREE) + ' Profile.Polygon Challenge Solution Brackets', '',
              'module | lines | closure | direct local imports']
    rows = []
    for m, deps in edges.items():
        report.append(f'{m} | {lengths[m]} | {len(closure(m))} | ' + (', '.join(deps) or 'Mathlib only'))
        links = ', '.join(f'<a href="#{d}">{d}</a>' for d in deps) or 'Mathlib only'
        rows.append(f'<tr id="{m}"><td><a href="../{PATHS[m]}">{m}</a></td>'
                    f'<td>{lengths[m]:,}</td><td>{len(closure(m))}</td><td>{links}</td></tr>')
    (DOC / 'Inventory.txt').write_text('\n'.join(report) + '\n')
    return f"""<p>{report[0]} Click a module name for its source or a dependency to follow the import graph. Counts include the named module and exclude Mathlib.</p>
<ol class="flow" aria-label="One path through the imports, from dependency to user">
<li>Planar paths<br><a href="#SLE.Curve.Core">Curve.Core</a></li>
<li>Ordered geometry<br><a href="#SLE.Curve">Curve</a></li>
<li>Radius on curves<br><a href="#SLE.OrderedRadius">OrderedRadius</a></li>
<li>Map the domain<br><a href="#SLE.RadiusTransport">RadiusTransport</a></li>
<li>Move the mark<br><a href="#SLE.MovingMark">MovingMark</a></li>
</ol>
<p>The import check rules out paths to <code>SLE.Internal</code> from the geometry and measure tools, the independent triangle example and the abstract review proof. <a href="Inventory.txt">Plain text inventory</a></p>
<div class="table"><table><thead><tr><th>Module</th><th>Lines</th><th>Closure</th><th>Direct local imports</th></tr></thead>
<tbody>{''.join(rows)}</tbody></table></div>"""


# Each entry gives its scope, the inspectable theorem name, file and informal reading.
CARDS = [
 ('Clocks and ordered curves', 'SLE.same_curve_iff_clock', 'Alignment',
  'Thesis (3.5) · paper (2.2) · additional comparison',
  'For finite continuous planar paths with no constant time interval, equality in the completion is equivalent to one endpoint-preserving change of clock.',
  'Take simultaneous limits of aligning clocks and their inverses. Strict order on both sides excludes jumps. A paused triangle explains the hypothesis.'),
 ('Testing a limit through representatives', 'SLE.RelativeTest.integral_tendsto_ae', 'Measure',
  'Reusable measure theory',
  'Finite measures are observed by a measurable map to a metric Borel space. If their images tend weakly to the image of a specified limit, bounded measurable tests converge under relative continuity almost everywhere at that limit.',
  'Test continuity against all representatives. Approximate from below by Lipschitz envelopes on the target, then repeat with the negative test.'),
 ('The ordinary bubble', 'Thesis.Bridge.proposition_1_1_5', 'Internal/Construction',
  'Thesis Thm. 3.3.4 and Prop. 1.1.5 · paper Thm. 2.1 and Prop. 1.5',
  'For 0 < κ < 4 and force weight zero, the construction supplies chords, a rooted bubble law and the pinned radius formula. Endpoint normalization is ε⁻ʰ with h = 8/κ − 1, from ε to 0.',
  'Use the Brownian driver and identify the ordered limit after a strict outer-radius cut. Prove the limiting paths avoid i before passing to marked representatives.'),
 ('Uniqueness after forgetting speed', 'SLE.Ordinary.law_unique', 'Bubble',
  'Ordered measure · fixed κ and real root',
  'Two realizations at the same parameter yield the same measure on ordered curves at every real root.',
  'Compare the finite restrictions at zero, then use translation. The conclusion leaves the choice of parametrization open.'),
 ('Diameter cutoff', 'SLE.Ordinary.diameter_endpoint', 'Cutoff',
  'Extension · root zero',
  'The rescaled chord measures restricted to diameter > s converge weakly to the same restriction of the bubble measure, for each s > 0.',
  'Dilation and σ-finiteness rule out positive atoms. Restrict the outer-radius limit at s/2 across a boundary of mass zero. The tail scales as s⁻ʰ.'),
 ('Conformal radius by a chart', 'SLE.radius_of_bijOn', 'Chart',
  'Thesis (1.9) · paper (1.9) · comparison',
  'Given a holomorphic bijection from the unit disk to the domain sending zero to the mark, the extremal radius equals the norm of its derivative at zero.',
  'Derive holomorphicity of the inverse, then apply Schwarz’s lemma. The theorem starts with the chart and leaves uniformization existence open.'),
 ('Pinned Gamma moment', 'SLE.Ordinary.moment', 'Bubble',
  'Thesis Prop. 1.1.5 · paper Prop. 1.5',
  'At root zero condition on enclosing i. Set R = Rad(D,i)/2, γ = √κ, Q = 2/γ + γ/2 and Δ = α(Q − α/2)/2. The moment of R to power 2Δ − 2 is finite exactly when γ/2 < α < Q + 2/γ.',
  'The angle diffusion gives the Gamma ratio. The extended nonnegative integral also records divergence at both endpoints.'),
 ('Enclosure and erasing a mark', 'SLE.Ordinary.integrate', 'Bubble',
  'Thesis Lemma 4.3.1 · paper Lemma 5.1',
  'For a nonnegative measurable test, integrate conditional laws over q in the upper half-plane with intensity c∗ kᵣ(q)ʰ. Divide the test by the enclosed Euclidean area.',
  'Use the enclosure mass and Tonelli. Integrating the enclosure indicator over marks supplies exactly the area being cancelled.'),
 ('A fixed interior mark', 'SLE.Ordinary.normalizedRadius_law', 'MovingMark',
  'Extension · real root r and q in the upper half-plane',
  'Given enclosure of q, the law of Rad(D,q)/(2 Im q) equals the pinned probability law at i for root zero.',
  'Map q to i and the root to zero. Control the real pole for this fixed mark and cancel the derivative against the height change.'),
 ('A random interior mark', 'SLE.random_mark', 'RandomMark',
  'Extension · compact window K of positive planar area in the upper half-plane',
  'On the normalized restriction of area on K times bubble measure to enclosed pairs, the mark and normalized radius are independent. The location density is proportional to kᵣ(q)ʰ.',
  'Prove joint measurability before integrating the fixed-mark law. The normalizing mass is finite and positive. The joint pushforward factors into its marginals.'),
 ('The actual planar interior', 'SLE.Ordinary.interiorRatio_indep', 'RandomMarkGeometry',
  'Extension · same sampling rule on representatives',
  'Independence holds when the radius is evaluated directly in the component of the planar complement containing the mark.',
  'Identify the bounded component for simple representatives almost surely. Transfer the ordered observable and its independence across that equality.'),
]


def results():
    raw = (DOC / 'Statements.txt').read_text()
    def theorem(name):
        match = re.search('^' + re.escape(name) + r'(?=[ .:]|$).*(?:\n[ \t]+.*)*', raw, re.M)
        require(name in RESULTS and match, 'Missing Lean statement for ' + name)
        return esc(match[0])
    contents = ['<div class="table"><table><thead><tr><th>Question</th><th>Scope</th><th>Lean declaration</th></tr></thead><tbody>']
    cards = []
    for title, name, file, scope, words, proof in CARDS:
        contents.append(f'<tr><td><a href="#{name}">{title}</a></td><td>{esc(scope)}</td>'
                        f'<td><code>{name}</code></td></tr>')
        cards.append(f"""<section id="{name}"><div class="eyebrow">{esc(scope)}</div><h2>{title}</h2>
<p>{esc(words)}</p><p>{esc(proof)}</p><details><summary>Lean statement · {name}</summary>
<pre>{theorem(name)}</pre></details><a href="../SLE/{file}.lean">Open the proof in {file}.lean</a></section>""")
    return ('<p>Here h = 8/κ − 1 and kᵣ(q) = Im q / |q − r|². The '
            '<a href="Review.md">review sheet</a> gives source pages and the '
            '<a href="Statements.txt">Lean export</a> includes definitions. Each result below has a checked type.</p>'
            + ''.join(contents) + '</tbody></table></div>' + ''.join(cards))


OVERVIEW = """
<div class="hero"><div>
<div class="eyebrow">Ordinary SLE · 0 &lt; κ &lt; 4 · ρ = 0</div>
<h1>A bubble and its interior mark</h1>
<p class="lead">How much does the location of a point tell us about the conformal radius it sees? With the sampling rule below, dividing the radius by twice the point’s height makes the two independent.</p>
<p><a href="theorems.html#SLE.random_mark">Read the theorem →</a> &nbsp; <a href="examples.html">Try a calculation</a></p>
</div>
<figure>
<svg viewBox="0 0 390 286" role="img" aria-label="Schematic of a loop rooted at r on the real axis enclosing q in a rectangular sampling window K. A dashed segment marks the height Im q.">
<path d="M18 250H372" stroke="#162f40" stroke-width="1.6"/>
<rect x="153" y="56" width="191" height="129" rx="2" fill="#fff9ed" stroke="#a54528" stroke-width="1.5" stroke-dasharray="5 4"/>
<path d="M129 250 C54 224 18 156 69 108 C119 66 123 11 199 24 C256 33 225 66 280 85 C336 109 318 182 247 189 C194 194 192 237 129 250Z" fill="#afd9ce" fill-opacity=".62" stroke="#076660" stroke-width="3.3"/>
<path d="M216 123V250" stroke="#a54528" stroke-width="1.6" stroke-dasharray="4 4"/>
<circle cx="129" cy="250" r="4.5" fill="#162f40"/><circle cx="216" cy="123" r="5" fill="#a54528"/>
<g font-family="Georgia,serif" font-size="21" font-style="italic" fill="#162f40">
<text x="122" y="275">r</text><text x="229" y="122">q</text><text x="219" y="222">Im q</text>
<text x="319" y="80" fill="#a54528">K</text><text x="87" y="117" fill="#075b53">η</text>
<text x="29" y="40">ℍ</text><text x="354" y="273">ℝ</text></g></svg>
<figcaption>One enclosed pair (q, η). Schematic only.</figcaption></figure></div>
<div class="pane cols">
<div><h3>1 · Form a product measure</h3><p>Fix a real root r. Take planar area on a compact window K of positive area in the upper half-plane, times the bubble measure at r.</p></div>
<div><h3>2 · Keep enclosed marks</h3><p>Restrict to loops enclosing q, then divide by the total mass. A loop receives weight proportional to the area of its interior inside K.</p></div>
<div><h3>3 · Normalize the radius</h3><p>Use the bounded component D containing q. Its conformal radius divided by 2 Im q lies in (0, 1] almost surely.</p></div>
</div>
<div class="math">U = Rad(D, q) / (2 Im q) &nbsp; &nbsp; Law(q, U) = Law(q) ⊗ ν<sub>κ</sub></div>
<p>The mark has density proportional to (Im q / |q − r|²)<sup>8/κ − 1</sup> on K. The other factor ν<sub>κ</sub> is the normalized radius law at i under the bubble rooted at zero conditioned to enclose i. A loop drawn from another probability law and then marked uniformly inside it need not have this property.</p>
<p><a href="RandomMark.md">Sampling and proof</a> · <a href="MovingMark.md">Moving a fixed mark</a> · <a href="Mathematics.md">Mathematical details</a></p>
<section><h2>From the endpoint limit to a radius law</h2>
<p>The starting point is the ordinary case of the endpoint limit attributed to Zhan and the radius formula in Da Wu’s thesis. The library constructs the Brownian realization, proves the moment formula including divergence and recovers the ordered law by integrating over marks.</p>
<p>The extensions compare clocks on paths with no pauses, change the endpoint cutoff to diameter, move the interior point and retain a random mark. The <a href="theorems.html">result map</a> separates these contributions. The <a href="Provenance.md">source record</a> documents AI assistance and scope.</p></section>
"""

EXAMPLE = """
<p class="lead">At κ = 8/3 the exponent is 2 and the mass constant is 1/4. For q = r + iy the kernel is 1/y, so the enclosure mass is 1/(4y²).</p>
<div class="math">y = 2 &nbsp; ⇒ &nbsp; mᵣ(E(r + 2i)) = 1/16</div>
<p>The <a href="../examples/consumer/Profile.lean">vertical profile</a> proves this for all real roots and positive heights with one import. To build only that example after installing the dependencies, run</p>
<pre>./run lake -d examples/consumer --no-cache --wfail build Profile</pre>
<p>To explore the law in the editor, open a Lean file in the project and use</p>
<pre>import SLE.RandomMarkGeometry
open SLE

#check exists_ordinary
#check Ordinary.enclosure_mass
#check Ordinary.normalizedRadius_law
#check random_mark
#check Ordinary.interiorRatio_indep</pre>
<section><h2>Why order and pauses matter</h2>
<p>Traverse the triangle 0 → 1 → i → 0. Reversing it preserves the endpoints and trace but separates the two ordered curves by at least 1/2. Inserting a final pause leaves the ordered curve unchanged even though one homeomorphism cannot produce the paused representative.</p>
<p>Dilate the paused triangle by 1 + 1/(n + 1). Its distance from the original in the timed sup norm stays at least one. Its point masses converge on the ordered space, and the integrals of bounded continuous clock-invariant tests converge. The <a href="../examples/consumer/Profile/Polygon.lean">polygon example</a> uses only the geometry and weak-convergence layers.</p></section>
<section><h2>Other checks to try</h2><ul>
<li><a href="../supplement/BubbleClock.lean">Finite weighted windows</a> and <a href="../supplement/Brackets.lean">a sign inequality</a>. Import these as BubbleClock and Brackets.</li>
<li><a href="../Tests/Endpoint.lean">Endpoint tests</a> · A sequence of simple arcs avoiding i converges to an inadmissible trace. At κ = 2, doubling the diameter threshold divides the mass by eight.</li>
<li><a href="../Tests/Bubble.lean">Moments</a> · Both zero powers give one. At κ = 2 and α = 3γ/2 the quarter moment is 1/2.</li>
<li><a href="../examples/consumer/Profile/Moving.lean">Moving a mark</a> · Convert a normalized threshold back to a physical radius.</li>
<li><a href="../examples/consumer/Profile/Random.lean">A random threshold</a> · Factor a joint event involving the mark and its radius.</li>
<li><a href="../Tests/RandomMark.lean">Windows</a> · Verify a disk and a subdisk, then see why a singleton cannot define this probability.</li>
</ul></section>
"""


def reproduce():
    def report(name):
        text = (DOC / name).read_text()
        require(text.startswith('PASS'), name)
        return text
    verification = report('Verification.txt')
    consumer = report('Downstream.txt')
    claim = report('Claim.txt')
    supplement = report('Supplement.txt')
    return f"""<p class="lead">Start with Lean 4.37.0, Git, a POSIX shell and Python 3.9 or later. The package pins all dependencies. Only the initial toolchain and dependency setup needs a download on a fresh machine.</p>
<pre>lake exe cache get
scripts/verify</pre>
<p>The script builds with warnings as errors, checks revisions and transitive axioms, replays the local modules, checks the separate consumer and statement, and regenerates this guide. It writes fresh verification reports under <code>docs</code>.</p>
<pre>{esc(chr(10).join(verification.splitlines()[:8]))}

{esc(consumer.splitlines()[0])}
{esc(claim.splitlines()[0])}
{esc(supplement.splitlines()[0])}</pre>
<h2>Read the evidence</h2>
<ul><li><a href="Reproduction.txt">Fresh local rebuild</a>, <a href="Verification.txt">proof audit</a> and <a href="Statements.txt">printed definitions and theorem types</a></li>
<li><a href="Clocks.md">Exponential clocks and signed estimates</a> · <a href="Supplement.txt">supplementary proof audit</a></li>
<li><a href="Downstream.txt">Separate package</a> and <a href="Claim.txt">Mathlib-only statement with its linked proof</a></li>
<li><a href="Comparison.txt">Original Stage 12 comparison</a> and <a href="thesis.sha256">frozen input hashes</a></li>
<li><a href="External.txt">External chart comparison</a> and <a href="Inventory.txt">module inventory</a></li></ul>
<p>Reproducing the two source comparisons requires the original inputs separately. See the <a href="../README.md">README</a>. Those inputs are unnecessary for checking the proofs.</p>
<aside>These checks establish Lean proofs of the displayed statements. Matching the intended mathematical objects and evaluating novelty require independent review. See the <a href="Review.md">review sheet</a>.</aside>"""


class Links(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids, self.links = set(), []

    def handle_starttag(self, tag, attrs):
        for k, v in attrs:
            if k == 'id':
                require(v not in self.ids, 'Duplicate id ' + v)
                self.ids.add(v)
            if k in ('href', 'src'):
                self.links.append(v)


def check_links():
    pages = {}
    for f in DOC.glob('*.html'):
        pages[f] = Links()
        pages[f].feed(f.read_text())
    links = [(f, l) for f, page in pages.items() for l in page.links]
    for f in [*DOC.glob('*.md'), *ROOT.glob('*.md')]:
        links.extend((f, l) for l in re.findall(r'\[[^]\n]+\]\(([^)\n]+)\)', f.read_text()))
    for f, link in links:
        uri = urlsplit(link)
        if uri.scheme == 'https' and f.suffix == '.md':
            continue
        require(not uri.scheme and not uri.netloc and not uri.path.startswith('/'), link)
        target = (f.parent / unquote(uri.path)).resolve() if uri.path else f
        require(ROOT in target.parents and target.exists(), (f.name, link))
        if uri.fragment and target.suffix == '.html':
            require(unquote(uri.fragment) in pages[target].ids, (f.name, link))
    print(f'PASS {len(pages)} offline pages, {len(links)} links inspected (external URLs excluded from resolution)')


def main():
    version = re.search('^version = "(.+)"$', (ROOT / 'lakefile.toml').read_text(), re.M)[1]
    content = [('', OVERVIEW), ('From claim to code', results()), ('A first calculation', EXAMPLE),
               ('Follow the dependencies', inventory()), ('Check the proofs', reproduce())]
    for i, (slug, title) in enumerate(NAV.items()):
        heading, body = content[i]
        if heading:
            body = f'<div class="eyebrow">{i+1:02} / 05 · {title}</div><h1>{heading}</h1>' + body
        nav = ' '.join(f'<a href="{p}.html"' + (' aria-current="page"' if p == slug else '')
                       + f'>{label}</a>' for p, label in NAV.items())
        after = list(NAV)[(i+1) % len(NAV)]
        page = f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{title} · SLE bubbles in Lean</title><link rel="icon" href="icon.svg"><link rel="stylesheet" href="style.css"></head>
<body><header><div class="wrap bar"><a class="brand" href="index.html">SLE bubbles <span>in Lean</span></a>
<nav aria-label="Guide">{nav}</nav></div></header>
<main class="wrap">{body}
<div class="next"><a href="#top">Back to top ↑</a><a href="{after}.html">{NAV[after]} →</a></div>
</main><footer class="wrap"><span>MIT · {version}</span><a href="../README.md">Project README</a></footer></body></html>
"""
        (DOC / (slug + '.html')).write_text(page.replace('<body>', '<body id="top">'))
    check_links()


if __name__ == '__main__':
    main()
