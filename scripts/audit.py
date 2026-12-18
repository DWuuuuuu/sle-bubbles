"""Run in the Lake environment after a successful build. Adapted from LeanCheck/verify.py."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LOCAL = ROOT / ".local" / "audit"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DECL = re.compile(r"^(?:noncomputable )?(theorem|lemma|instance|abbrev|def|structure)\s+(\S+)")
REPORT = re.compile(r"^'(\S+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)$")
FILES = [Path(x + ".lean") for x in ("SLE", "Tests")] + sorted(
    p.relative_to(ROOT) for d in ("SLE", "Tests") for p in (ROOT / d).rglob("*.lean")
)
DEFINITIONS = """
Thesis.Rooted.Clock Thesis.Rooted.frechet Thesis.Rooted.Curve Thesis.Rooted.quotientPath
Thesis.Rooted.Arc Thesis.Rooted.Root Thesis.Rooted.SimpleArc Thesis.Rooted.SimpleRoot
Thesis.Rooted.PlanarChord Thesis.Rooted.PlanarChords Thesis.Rooted.Bubble Thesis.Rooted.ordered
Thesis.Rooted.experiments Thesis.Rooted.WeakEndpoint Thesis.Rooted.regionAbove
Thesis.Rooted.AtCut Thesis.Rooted.ArcTest Thesis.Rooted.scaleTest Thesis.Rooted.domain
Thesis.Rooted.encloses Thesis.Rooted.planarRadius Thesis.Rooted.Formula
Thesis.Radius.delta Thesis.Radius.Q Thesis.Radius.shape Thesis.Angle.massConstant
Thesis.Enclosure.E Thesis.Enclosure.openWind Thesis.Enclosure.law Thesis.Enclosure.area
Thesis.Enclosure.weight Thesis.Enclosure.intensity Thesis.Enclosure.mixture
SLE.Ordinary SLE.Ordinary.law SLE.normalization SLE.RelativeTest SLE.pinnedAt SLE.Ordinary.marked
SLE.extremalRadius SLE.diskSizes SLE.traceGraph SLE.curveTrace SLE.slitDomain
SLE.markedComponent SLE.normalizedRadius SLE.pinPoint
SLE.enclosedPairs SLE.randomRadius SLE.markWeight SLE.markMass SLE.weightedMarks SLE.markLaw
SLE.Ordinary.radiusLaw SLE.Ordinary.areaMarked SLE.Ordinary.randomMarked
SLE.orderedPair SLE.interiorRatio SLE.Ordinary.randomMarkedLift RandomChecks.disk
SLE.NoPause SLE.RelativeTestAt SLE.DegreeOne SLE.Ordinary.gaugeChords
""".split()
RESULTS = """
Thesis.Bridge.avoids Thesis.Bridge.regular_limit Thesis.Bridge.canonical
Thesis.Bridge.proposition_1_1_5 Thesis.Bridge.unique_ordered Thesis.Enclosure.lemma_4_3_1
Thesis.Enclosure.shifted_inside Thesis.Enclosure.clear_ae Thesis.Enclosure.covariance
SLE.exists_ordinary SLE.Ordinary.law_unique SLE.Ordinary.weakEndpoint SLE.Ordinary.invariant_tests
SLE.Ordinary.infinite SLE.Ordinary.finite_diameter SLE.Ordinary.mass_lift SLE.Ordinary.moment
SLE.Ordinary.enclosure_mass SLE.Ordinary.enclosure_probability SLE.Ordinary.integrate
SLE.Ordinary.marked_translate SLE.Ordinary.marked_pin SLE.RelativeTest.integral_tendsto
SLE.radius_of_chart SLE.test_limit
SLE.radius_component SLE.radius_map_le SLE.extremalRadius_lsc SLE.curveTrace_eq
SLE.markedComponent_eq SLE.normalizedRadius_path SLE.normalizedRadius_joint
SLE.normalizedRadius_bounds SLE.upper_radius SLE.normalizedRadius_ratio
SLE.twist_deriv SLE.twist_height SLE.twist_component_image SLE.twist_radius
SLE.plus_radius SLE.pinPoint_center SLE.pinPoint_deriv_norm SLE.normalizedRadius_forget
SLE.normalizedRadius_pin SLE.enclosed_component SLE.normalizedRadius_enclosed
SLE.Ordinary.conditioned_forget SLE.Ordinary.geometric_lift_ae
SLE.Ordinary.normalizedRadius_pin_ae SLE.Ordinary.radius_distribution_probability
SLE.Ordinary.normalizedRadius_law SLE.Ordinary.radius_at_two_marks
SLE.Ordinary.normalizedRadius_law_lift SLE.Ordinary.normalizedRadius_ae
SLE.Ordinary.marked_moment SLE.moving_mark
MovingChecks.boundary_only MovingChecks.mark_on_trace MovingChecks.vertical_chart
MovingChecks.off_axis_chart MovingChecks.pole_exception MovingChecks.quarter_moment MovingChecks.both_poles
SLE.map_restrict_prod_of_cond SLE.map_snd_restrict_prod SLE.map_cond_univ SLE.cond_prod_univ
SLE.enclosedPairs_meas SLE.randomRadius_meas SLE.markWeight_meas SLE.markWeight_pos
SLE.markMass_pos SLE.markMass_lt_top SLE.markLaw_apply SLE.markLaw_probability
SLE.Ordinary.radiusLaw_probability SLE.Ordinary.normalization_bounds
SLE.Ordinary.areaMarked_curve SLE.Ordinary.areaMarked_map SLE.Ordinary.areaMarked_mass
SLE.Ordinary.areaMarked_bounds SLE.Ordinary.randomMarked_probability SLE.Ordinary.randomMarked_curve
SLE.Ordinary.randomMarked_map SLE.Ordinary.randomMarked_mark SLE.Ordinary.randomMarked_radius
SLE.Ordinary.randomMarked_indep SLE.Ordinary.randomMarked_mark_apply
SLE.Ordinary.randomMarked_mark_pos_iff SLE.Ordinary.randomMarked_radius_cond
SLE.Ordinary.randomMarked_ae SLE.Ordinary.randomMarked_moment
SLE.Ordinary.randomMarked_no_mark_atoms SLE.Ordinary.randomMarked_radius_nonconstant SLE.random_mark
SLE.Ordinary.randomMarkedLift_map SLE.Ordinary.randomMarkedLift_probability
SLE.Ordinary.randomMarkedLift_geometry SLE.Ordinary.interiorRatio_ae
SLE.Ordinary.interiorRatio_aemeasurable SLE.Ordinary.interiorRatio_indep
RandomChecks.disk_window RandomChecks.disk_example RandomChecks.subdisk_moment
RandomChecks.off_axis_weight RandomChecks.singleton_window RandomChecks.both_poles
SLE.approximate_clock SLE.reparametrize_monotone SLE.noPause_of_simple SLE.same_curve_iff_clock
SLE.holomorphic_inverse SLE.radius_of_bijOn SLE.radius_chart_iff
SLE.RelativeTest.integral_tendsto_ae SLE.tendsto_restrict_of_null_frontier
SLE.diameter_degreeOne SLE.extent_degreeOne SLE.Ordinary.gauge_scale SLE.Ordinary.gauge_no_atoms
SLE.Ordinary.gauge_tail SLE.Ordinary.gauge_endpoint SLE.Ordinary.diameter_endpoint
SLE.Ordinary.diameter_no_atoms SLE.Ordinary.arc_extent_le_diameter SLE.Ordinary.diameter_mass
PathChecks.same_curve PathChecks.midpoint_fails PathChecks.reverse_separated
EndpointChecks.clock_on_simple_roots EndpointChecks.admissible_simple EndpointChecks.arch_limit
EndpointChecks.arch_not_represented EndpointChecks.boundary_matters EndpointChecks.twice_diameter
EndpointChecks.chart_without_inverse
""".split()


def run(*args):
    result = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        sys.exit(result.stdout or f"Failed: {args}")
    return result.stdout.strip()


def declarations(files=FILES, required=DEFINITIONS + RESULTS):
    names = {}
    for p in files:
        code = (ROOT / p).read_text()
        if not code.startswith("module\n"):
            sys.exit(f"Missing module header: {p}")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", code):
            sys.exit(f"Unexpected proof token: {p}")
        stack = []
        for line in code.splitlines():
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line.startswith("end "):
                if not stack or stack.pop() != line.split()[1]:
                    sys.exit(f"Namespace mismatch in {p} at {line}")
            match = DECL.match(line)
            if match:
                kind, name = match.groups()
                full = ".".join(stack + [name])
                if full in names:
                    sys.exit(f"Duplicate: {full}")
                names[full] = kind
        if stack:
            sys.exit(f"Open namespaces in {p}: {stack}")
    for full in required:
        if full not in names:
            sys.exit(f"Declaration missing from source inventory: {full}")
    return names


def main():
    LOCAL.mkdir(parents=True, exist_ok=True)
    names = declarations()
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    for pkg in manifest["packages"]:
        if run("git", "-C", ".lake/packages/" + pkg["name"], "rev-parse", "HEAD") != pkg["rev"]:
            sys.exit(f"Revision mismatch for {pkg['name']}")
        run("git", "-C", ".lake/packages/" + pkg["name"], "diff", "--quiet", "HEAD", "--")
    compiler = run("lean", "--version")
    if (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1] not in compiler:
        sys.exit(f"Compiler mismatch: {compiler}")
    print(compiler, flush=True)
    print(f"Checked {len(manifest['packages'])} dependency revisions. Auditing {len(names)} names.", flush=True)
    audit = LOCAL / "Audit.lean"
    audit.write_text("import SLE\nimport Tests\n" +
                     "".join(f"#print axioms {n}\n" for n in names) +
                     '#eval IO.println "STATEMENTS_BEGIN"\n' +
                     "".join(f"#print {n}\n" for n in DEFINITIONS) +
                     "".join(f"#check {n}\n" for n in RESULTS))
    output = run("lean", "-DwarningAsError=true", str(audit.relative_to(ROOT)))
    (LOCAL / "full.txt").write_text(output + "\n")
    report, sep, statements = output.partition("STATEMENTS_BEGIN\n")
    if not sep:
        sys.exit("Missing statement report")
    seen = set()
    for line in report.splitlines():
        m = REPORT.fullmatch(line.strip())
        if not m:
            sys.exit(f"Unexpected axiom report: {line}")
        name, axioms = m.groups()
        used = set(axioms.split(", ")) if axioms else set()
        if used - ALLOWED or name in seen or name not in names:
            sys.exit(f"Unexpected name or axiom: {line}")
        seen.add(name)
    if seen != set(names):
        sys.exit(f"Missing names: {set(names) - seen}")
    print(f"Passed the axiom check. Replaying {len(FILES)} local modules.", flush=True)
    replay = run("leanchecker", "--verbose", "SLE", "Tests").splitlines()
    expected = sorted("replaying " + ".".join(p.with_suffix("").parts) for p in FILES)
    if sorted(replay) != expected:
        sys.exit(f"Unexpected module replay log: {replay}")
    lines = [
        "PASS", compiler, f"Mathlib {manifest['packages'][0]['rev']}",
        f"Checked {len(manifest['packages'])} pinned Git revisions",
        f"Replayed {len(FILES)} local modules against their imports with leanchecker",
        f"Audited {len(names)} named declarations including "
        f"{sum(v in ('theorem','lemma') for v in names.values())} theorems and lemmas",
        "The inventory covers non-private, explicitly named declarations at the start of a line.",
        "Allowed axioms: propext, Classical.choice, Quot.sound",
        "This checks proofs relative to statements. It does not assess mathematical novelty.",
        "", "Replay", *expected, "", "Selected transitive axiom reports",
    ]
    lines += [line for line in report.splitlines() if line.split("'")[1] in RESULTS]
    lines += ["", "SHA-256"]
    for p in FILES + [Path(x) for x in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                                          "run", "scripts/audit.py", "scripts/verify", "docs/thesis.sha256")]:
        lines.append(hashlib.sha256((ROOT / p).read_bytes()).hexdigest() + "  " + str(p))
    (ROOT / "docs/Statements.txt").write_text(statements)
    (ROOT / "docs/Verification.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines[:6]), flush=True)


if __name__ == "__main__":
    main()
