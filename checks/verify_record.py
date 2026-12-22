"""Check the saved source identities and replay coverage without invoking Lean.

Run python -B checks/verify_record.py from the project root. This checks for
mismatched files and old reports. Only an actual Lean run rechecks the proofs.
"""
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
EVIDENCE = ROOT / 'verification-genus'


def require(condition, problem):
    if not condition:
        raise ValueError(problem)


def check(entries, label):
    names = set()
    for line in entries:
        digest, name = line.split('  ', 1)
        path = (ROOT / name).resolve()
        require(path.is_relative_to(ROOT), f'Outside project root: {name}')
        require(name not in names, f'Repeated entry: {name}')
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest,
                f'Changed file: {name}')
        names.add(name)
    print(f'Checked {len(names)} {label}.')
    return names


def main():
    source = check((EVIDENCE / 'sources.sha256.txt').read_text(encoding='utf-8').splitlines(),
                   'Lean source digests')
    on_disk = {p.relative_to(ROOT).as_posix() for root in ('Schubert', 'Gap')
               for p in [ROOT / (root+'.lean'), *(ROOT/root).rglob('*.lean')]}
    require(on_disk == source, f'Changed module set: {sorted(on_disk ^ source)}')
    log = (EVIDENCE / 'replay.txt').read_text(encoding='utf-8')
    modules = re.findall(r'^replayed (\S+) (\d+)\s*$', log, re.M)
    size = sum(int(n) for _, n in modules)
    require(sorted(m.replace('.', '/')+'.lean' for m, _ in modules) == sorted(source),
            'Different source and replay module lists')
    require(log.strip().splitlines()[-1] ==
            f'Passed {len(source)} modules with {size} constant entries',
            'Inconsistent replay total')
    print(f'Replay coverage matches the source set, {size} constant entries.')
    bundle = ROOT / 'MANIFEST.sha256'
    if bundle.exists():
        files = check(bundle.read_text(encoding='utf-8').splitlines(), 'archive member digests')
        require(source <= files, 'Incomplete archive manifest')


if __name__ == '__main__':
    main()
