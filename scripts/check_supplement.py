"""Audit and replay the extra Lean modules in the root Lake environment."""
import hashlib
from pathlib import Path
from audit import ALLOWED, REPORT, LOCAL, ROOT, declarations, run

FILES = [Path('supplement/BubbleClock.lean'), Path('supplement/Brackets.lean')]
REQUIRED = ['BubbleClock.' + n for n in
            'pinned clock_law joint finite_window product_law rate_conversion'.split()]
REQUIRED += ['Brackets.' + n for n in 'residual_zero residual_sign mixture_sign'.split()]


def main():
    LOCAL.mkdir(parents=True, exist_ok=True)
    names = declarations(FILES, REQUIRED)
    modules = [p.stem for p in FILES]
    if any(line.startswith(('public import SLE', 'import SLE')) for line in
           (ROOT / FILES[1]).read_text().splitlines()):
        raise SystemExit("The interpolation argument must be independent of SLE")
    query = LOCAL / 'ClockQuery.lean'
    query.write_text(''.join('import '+n+'\n' for n in modules)
                     + ''.join('#print axioms '+n+'\n' for n in names)
                     + ''.join('#check '+n+'\n' for n in REQUIRED))
    output = run('lean', '-DwarningAsError=true', str(query.relative_to(ROOT)))
    for n, line in zip(names, output.splitlines()):
        m = REPORT.fullmatch(line)
        if not m or m[1] != n or (m[2] and set(m[2].split(', ')) - ALLOWED):
            raise SystemExit('Unexpected axiom report: '+line)
    if len(output.splitlines()) <= len(names):
        raise SystemExit('Incomplete supplement report')
    replay = run('leanchecker','--verbose', *modules).splitlines()
    if sorted(replay) != sorted('replaying '+n for n in modules):
        raise SystemExit(str(replay))
    lines = [f'PASS 2 supplementary modules, {len(REQUIRED)} public theorems and {len(names)} named declarations',
             *replay, '', output, '', 'SHA-256']
    for p in [*FILES, Path('scripts/check_supplement.py')]:
        lines.append(hashlib.sha256((ROOT/p).read_bytes()).hexdigest()+'  '+str(p))
    (ROOT/'docs/Supplement.txt').write_text('\n'.join(lines)+'\n')
    print(lines[0])


if __name__ == '__main__':
    main()
