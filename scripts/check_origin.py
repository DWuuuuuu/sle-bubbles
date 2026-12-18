"""Compare the vendored proof bodies with the frozen local thesis source tree."""
import argparse
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOPICS = ("ExitLaw AngleDiffusion CapacityTime ConformalGeometry LoewnerFlow "
          "SimpleTrace Transience Endpoint BoundaryHitting Tightness Construction Enclosure").split()
PARTS = [
    ("Stage8/Clock.lean", "abbrev Time", "def rush"),
    ("Stage8/Plane.lean", "abbrev Plane", "/-- Oriented paths"),
    ("Stage8/Distance.lean", "/-- Clocks", "end Thesis.Rooted"),
    ("Stage8/Curve.lean", "/-- A copy", "theorem quotient_equal"),
    ("Stage8/Extent.lean", "theorem frechet_norm", "def forgetSpeed"),
]
# Expanded imports can make formerly unambiguous short names ambiguous.
RENAMES = {
    "Stage2/Weak.lean": [("[moment, Real.rpow_natCast] at eq", "[Thesis.Radius.moment, Real.rpow_natCast] at eq")],
}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def strip_imports(text):
    return re.sub(r"^module\n|^public import [^\n]+\n", "", text, flags=re.M).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("thesis", type=Path, help="LeanCheck directory at the recorded revision")
    args = parser.parse_args()
    sources = {}
    for line in (ROOT / "docs/thesis.sha256").read_text().splitlines():
        digest, name = line.split("  ")
        data = (args.thesis / name).read_bytes()
        require(hashlib.sha256(data).hexdigest() == digest, f"Original file changed: {name}")
        sources[name] = data.decode()
    visited = set()

    def visit(name):
        if name in visited:
            return
        visited.add(name)
        for dep in re.findall(r"^public import (Stage\S+)", sources[name], re.M):
            visit(dep.replace(".", "/") + ".lean")

    visit("Stage12.lean")
    require(visited == set(sources), "Manifest differs from Stage12 dependency closure")
    moved = ""
    for name, start, end in PARTS:
        s = sources[name]
        i = s.index(start)
        j = s.index(end, i)
        moved += s[i:j]
        sources[name] = s[:i] + s[j:]
    core = (ROOT / "SLE/Curve/Core.lean").read_text()
    require(core.split("namespace Thesis.Rooted\n\n", 1)[1] == moved + "end Thesis.Rooted\n",
            "Curve.Core differs from source fragments")
    distance = sources.pop("Stage8/Distance.lean")
    require(distance.endswith("namespace Thesis.Rooted\n\nend Thesis.Rooted\n"), "Distance has a remainder")
    expected = {}
    for name, s in sources.items():
        body = strip_imports(s)
        if "/" not in name:
            require(re.fullmatch(r"/-! [^\n]* -/", body), f"Unexpected declarations: {name}")
            continue
        for before, after in RENAMES.get(name, []):
            require(body.count(before) == 1, f"Bad qualification rule: {name}")
            body = body.replace(before, after)
        expected[name] = body
    found = set()
    for n, topic in enumerate(TOPICS, start=1):
        path = ROOT / "SLE/Internal" / (topic + ".lean")
        s = path.read_text()
        require(not strip_imports(s.split("-- Source: ", 1)[0]), f"Unexpected preamble: {topic}")
        for name, block in re.findall(r"^-- Source: (\S+)\n(.*?)(?=^-- Source: |\Z)", s, re.M | re.S):
            require(name.startswith(f"Stage{n}/") and name not in found, f"Bad location: {name}")
            require(block.strip() == expected[name] + "\n\nend\nend", f"Body differs: {name}")
            found.add(name)
    require(found == set(expected), f"Missing sections: {set(expected) - found}")
    print(f"PASS {len(visited)} source hashes and import closure, {len(found)} bodies, "
          f"{len(PARTS)} moved fragments, {sum(map(len, RENAMES.values()))} explicit name qualifications")


if __name__ == "__main__":
    main()
