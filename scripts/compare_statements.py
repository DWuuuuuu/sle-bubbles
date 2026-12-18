"""Optional comparison against compiled LeanCheck modules. Purely textual after elaboration."""
import argparse
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from audit import DEFINITIONS, RESULTS, ROOT, LOCAL


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("thesis", type=Path, help="Already built LeanCheck directory")
    src = parser.parse_args().thesis.resolve()
    subprocess.run([sys.executable, str(ROOT / "scripts/check_origin.py"), str(src)], check=True)
    names = DEFINITIONS + RESULTS
    text = (LOCAL / "full.txt").read_text().split("STATEMENTS_BEGIN\n", 1)[1]
    cuts = []
    for name in names:
        m = re.search(r"^(?:@\[reducible\] )?(?:(?:def|structure) )?" + re.escape(name) +
                      r"(?=[ .:]|$)", text, re.M)
        if m is None:
            sys.exit(f"Missing printed statement: {name}")
        cuts.append(m.start())
    if sorted(cuts) != cuts:
        sys.exit("Unexpected order in statement report")
    cuts.append(len(text))
    checks = {n: text[i:j].strip() for n, i, j in zip(names, cuts, cuts[1:])
              if n.startswith("Thesis.")}
    new = "\n".join(checks.values()) + "\n"
    manifest = json.loads((src / "lake-manifest.json").read_text())
    imports = [src / ".lake/build/lib/lean"] + [
        src / manifest["packagesDir"] / p["name"] / ".lake/build/lib/lean"
        for p in manifest["packages"]
    ]
    if not (imports[0] / "Stage12.olean").is_file():
        sys.exit("The original Stage12.olean is required for this optional comparison.")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, imports)), LEAN_NUM_THREADS="1")
    with TemporaryDirectory(dir=LOCAL) as tmp:
        pilot = Path(tmp) / "Original.lean"
        pilot.write_text("import Stage12\n" + "".join(
            ("#print " if n in DEFINITIONS else "#check ") + n + "\n" for n in checks))
        result = subprocess.run(["./run", "lean", "-DwarningAsError=true", str(pilot.relative_to(ROOT))],
                                cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                text=True)
    if result.returncode:
        sys.exit(result.stdout)
    old = result.stdout.strip() + "\n"
    if old != new:
        sys.exit("".join(difflib.unified_diff(old.splitlines(True), new.splitlines(True),
                                              fromfile="Stage12", tofile="SLE")))
    msg = f"PASS {len(checks)} matching Lean outputs from the original Stage12 and the extracted package"
    lines = [msg, "The comparison includes printed definitions and theorem types.",
             "Only surrounding whitespace on each extracted block was stripped.",
             "It does not compare proof terms or prove correspondence with informal mathematics.",
             "SHA-256 of combined matching output: " + hashlib.sha256(new.encode()).hexdigest(),
             "", *[("#print " if n in DEFINITIONS else "#check ") + n for n in checks]]
    (ROOT / "docs/Comparison.txt").write_text("\n".join(lines) + "\n")
    print(msg)


if __name__ == "__main__":
    main()
