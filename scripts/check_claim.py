"""Run under lake env. Elaborate the statement with just Mathlib, then link and replay."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import re
from audit import ALLOWED, LOCAL, REPORT, ROOT, declarations, run

FILES = [Path('review/Challenge.lean'), Path('review/Solution.lean')]


def main():
    names = declarations(FILES, ['MarkReview.Claim', 'MarkReview.solution'])
    code = (ROOT / FILES[0]).read_text()
    imports = re.findall(r'^(?:public )?import (\S+)', code, re.M)
    if not imports or not all(m.startswith('Mathlib.') for m in imports):
        raise SystemExit('Challenge must use only Mathlib')
    if len(code.encode()) > 100 * 1024 or len(code.splitlines()) > 1000:
        raise SystemExit('Challenge exceeds the size budget')
    LOCAL.mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory(dir=LOCAL) as tmp:
        original = os.environ['LEAN_PATH'].split(os.pathsep)
        # Remove all local modules from the statement environment.
        mathlib = [d for d in original if '.lake/packages/' in d or '.lake\\packages\\' in d]
        os.environ['LEAN_PATH'] = os.pathsep.join(mathlib)
        for p in FILES:
            if p.stem == 'Solution':
                os.environ['LEAN_PATH'] = os.pathsep.join([tmp, *original])
            run('lean', '-DwarningAsError=true', '-R', 'review', '-o',
                str(Path(tmp) / (p.stem + '.olean')), str(p))
        test = Path(tmp) / 'Report.lean'
        test.write_text('import Solution\n' + ''.join(f'#print axioms {n}\n' for n in names))
        lines = run('lean', '-DwarningAsError=true', str(test)).splitlines()
        if len(lines) != len(names):
            raise SystemExit(f'Unexpected reports: {lines}')
        for name, line in zip(names, lines):
            m = REPORT.fullmatch(line)
            if not m or m[1] != name or (m[2] and set(m[2].split(', ')) - ALLOWED):
                raise SystemExit('Unexpected report: ' + line)
        replay = sorted(run('leanchecker', '--verbose', 'Challenge', 'Solution').splitlines())
        if replay != ['replaying Challenge', 'replaying Solution']:
            raise SystemExit(f'Unexpected replays: {replay}')
    results = ['PASS separate Mathlib-only statement and project proof',
               'Abstract marked-product result. The SLE application is checked separately.',
               f'Challenge size: {len(code.splitlines())} lines, {len(code.encode())} bytes',
               *imports, '', *lines, *replay, '', 'SHA-256']
    results += [hashlib.sha256((ROOT / p).read_bytes()).hexdigest() + '  ' + str(p)
                for p in FILES + [Path('scripts/check_claim.py')]]
    (ROOT / 'docs/Claim.txt').write_text('\n'.join(results) + '\n')
    print(results[0])


if __name__ == '__main__':
    main()
