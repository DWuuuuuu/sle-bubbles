"""Build the separate example workspace. Audit and replay every Profile module."""
import hashlib
import json
from pathlib import Path
from audit import ALLOWED, LOCAL, REPORT, ROOT, declarations, run

BASE = Path('examples/consumer')
FILES = [BASE / 'Profile.lean'] + sorted(p.relative_to(ROOT)
    for p in (ROOT / BASE / 'Profile').rglob('*.lean'))
MODULES = ['.'.join(p.relative_to(BASE).with_suffix('').parts) for p in FILES]
CMD = ['./run', 'lake', '-d', str(BASE)]


def main():
    def pins(folder):
        return {d['name']: d['rev'] for d in json.loads(
            (folder / 'lake-manifest.json').read_text())['packages'] if d['type'] == 'git'}

    if pins(ROOT / BASE) != pins(ROOT) or (ROOT / BASE / 'lean-toolchain').read_bytes() != (
            ROOT / 'lean-toolchain').read_bytes():
        raise SystemExit('Downstream toolchain or manifest differs')
    names = declarations(FILES, [])
    LOCAL.mkdir(parents=True, exist_ok=True)
    build = CMD + ['--no-cache', '--wfail', 'build', *MODULES]
    output = run(*build)
    (LOCAL / 'consumer-build.log').write_text(output + '\n')
    print('Consumer build passed', flush=True)
    test = LOCAL / 'InspectConsumer.lean'
    test.write_text(''.join(f'import {m}\n' for m in MODULES) +
                    ''.join(f'#print axioms {n}\n' for n in names))
    reports = run(*CMD, 'env', 'lean', '-DwarningAsError=true', str(test)).splitlines()
    found = set()
    for line in reports:
        m = REPORT.fullmatch(line)
        if not m:
            raise SystemExit('Unexpected output: ' + line)
        name, axs = m.groups()
        if name in found or (axs and set(axs.split(', ')) - ALLOWED):
            raise SystemExit('Invalid axiom report: ' + line)
        found.add(name)
    if found != set(names):
        raise SystemExit('Consumer declaration mismatch')
    replay = CMD + ['env', 'leanchecker', '--verbose', 'Profile']
    lines = sorted(run(*replay).splitlines())
    if lines != sorted('replaying ' + name for name in MODULES):
        raise SystemExit(f'Unexpected module replay: {lines}')
    paths = FILES + [BASE / f for f in ['lake-manifest.json','lakefile.toml','lean-toolchain']]
    results = [f'PASS {len(MODULES)} downstream modules and {len(names)} named declarations',
               'Local path dependency on the library with a separate manifest and shared package cache.',
               'The job checks toolchain and dependency pins, builds and tests all example modules.',
               '', ' '.join(build), ' '.join(replay), '', *lines, '', *reports, '', 'SHA-256']
    results += [hashlib.sha256((ROOT / p).read_bytes()).hexdigest() + '  ' + str(p)
                for p in paths + [Path('scripts/check_consumer.py')]]
    (ROOT / 'docs/Downstream.txt').write_text('\n'.join(results) + '\n')
    print(results[0], flush=True)


if __name__ == '__main__':
    main()
