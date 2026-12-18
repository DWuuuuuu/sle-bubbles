"""Check the optional external disk definition from an exact, user-supplied Git blob."""
import hashlib
from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
PIN = '7a0bf58158ba0a88bd5a1bc866b74dd73e39900b'
REV = '7a6e17afaabfc0d2c2a44ae4d507ce009b0117e3'
URL = 'https://github.com/leobon12/lean-formalizations/blob/' + REV + '/InteractingSLE/Frozen/Spec/IsConformalRadius.lean'
CHECK = """
open SLE Set Metric
theorem external_radius {D : Set ℂ} {z : ℂ} {r : ℝ}
    (h : InteractingSLE.IsConformalRadius D z r) : extremalRadius D z = r := by
  obtain ⟨φ,hφ,hb,hz,rfl⟩ := h
  exact radius_of_bijOn hφ hb hz

theorem external_iff {D : Set ℂ} {z : ℂ} {r : ℝ}
    (h : ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 1) ∧ BijOn u (ball 0 1) D ∧ u 0 = z) :
    InteractingSLE.IsConformalRadius D z r ↔ extremalRadius D z = r :=
  radius_chart_iff h

#print axioms external_radius
#print axioms external_iff
"""

if len(sys.argv) != 2:
    sys.exit('Supply the original unmodified file from ' + URL)
blob = Path(sys.argv[1]).read_bytes()
if hashlib.sha1(f'blob {len(blob)}\0'.encode() + blob).hexdigest() != PIN:
    sys.exit('External source differs from the pinned Git blob')
local = ROOT / '.local'
local.mkdir(exist_ok=True)
with TemporaryDirectory(dir=local) as tmp:
    test = Path(tmp) / 'External.lean'
    test.write_text("import SLE.Chart\n" + blob.decode() + "\n" + CHECK)
    cmd = ['./run', 'lake', 'env', 'lean', '-DwarningAsError=true', str(test.relative_to(ROOT))]
    out = subprocess.run(cmd, check=True, cwd=ROOT, text=True, stdout=subprocess.PIPE).stdout
if out.count('depends on axioms: [propext, Classical.choice, Quot.sound]') != 2:
    sys.exit(out)
report = '\n'.join(['PASS', URL, 'Git blob ' + PIN,
    'Checked the original definition under the local toolchain with SLE.Chart in scope.',
    'No other part of the external project was imported or tested.',
    'SLE/Chart.lean SHA-256 ' + hashlib.sha256((ROOT/'SLE/Chart.lean').read_bytes()).hexdigest(),
    CHECK.strip(), out])
(ROOT / 'docs/External.txt').write_text(report)
print(report)
