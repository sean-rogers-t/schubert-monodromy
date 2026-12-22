"""Rebuild every Schubert and Gap source with no project objects in the starting import path.

Run after lake build, from the project root:
    lake env python -B checks/fresh_genus.py --workers 3
The stock toolchain and external dependencies are shared. Output and logs go to
a new local .lake/fresh-* directory. No existing builds are removed.
"""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import tempfile
import time


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def modules():
    files = dict(Schubert=Path('Schubert.lean'))
    files.update(('Schubert.' + p.stem, p) for p in Path('Schubert').glob('*.lean'))
    files['Gap'] = Path('Gap.lean')
    files.update(('Gap.' + p.stem, p) for p in Path('Gap').glob('*.lean'))
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', type=int, default=2)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('workers must be positive')
    start = time.monotonic()
    files = modules()
    checksums = {k: digest(v) for k, v in files.items()}
    pattern = re.compile(r'^\s*(?:public\s+)?import\s+(?:all\s+)?((?:Schubert|Gap)(?:\.\w+)?)\b', re.M)
    deps = {k: set(pattern.findall(v.read_text(encoding='utf-8-sig'))) for k, v in files.items()}
    if set(files).difference(*deps.values()) != {'Gap'}:
        raise ValueError('unexpected unimported modules')
    root = Path.cwd().resolve()
    packages = root / '.lake' / 'packages'
    dest = Path(tempfile.mkdtemp(prefix='fresh-', dir=root / '.lake'))
    (dest / 'Schubert').mkdir()
    (dest / 'Gap').mkdir()
    print(f'Fresh directory {dest}', flush=True)
    env = os.environ.copy()
    env['LEAN_NUM_THREADS'] = '1'
    sysroot = Path(subprocess.check_output(['lean', '--print-prefix'], text=True).strip())
    lean = str(sysroot / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean'))
    external = []
    for entry in env['LEAN_PATH'].split(os.pathsep):
        if not entry:
            continue
        path = Path(entry).resolve()
        if not (path.is_relative_to(packages) or path.is_relative_to(sysroot)):
            continue
        if any((path / name).exists() for name in ('Schubert.olean','Schubert','Gap.olean','Gap')):
            raise ValueError(f'unexpected project objects in {path}')
        external.append(path)
    if not any((p / 'Mathlib').exists() for p in external):
        raise RuntimeError('Run via lake env with a local mathlib checkout')
    env['LEAN_PATH'] = os.pathsep.join(map(str, [dest, *external]))
    (dest / 'search-path.txt').write_text(env['LEAN_PATH'], encoding='utf-8')
    (dest / 'source-sha256.txt').write_text(
        ''.join(f'{checksums[k]}  {files[k].as_posix()}\n' for k in sorted(files)), encoding='utf-8')
    subprocess.run([lean, '--version'], env=env, check=True)
    print(f'Starting {len(files)} modules, {args.workers} processes, one thread per Lean process.',
          flush=True)

    def build(key):
        path = files[key]
        out = (dest / path).with_suffix('.olean')
        command = [lean, '-o', str(out), str(path)]
        result = subprocess.run(command, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.stdout:
            out.with_suffix('.log').write_bytes(result.stdout)
            print(result.stdout.decode('utf-8', errors='replace'), flush=True)
        if result.returncode or not out.is_file():
            raise RuntimeError(f'compilation failed for {key}')

    sorter = TopologicalSorter(deps)
    sorter.prepare()
    tasks = {}
    count = 0
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        try:
            while sorter.is_active():
                for key in sorted(sorter.get_ready()):
                    tasks[pool.submit(build, key)] = key
                done, _ = wait(tasks, return_when=FIRST_COMPLETED)
                for task in done:
                    key = tasks.pop(task)
                    task.result()
                    sorter.done(key)
                    count += 1
                    print(f'{count}/{len(files)} {key} {int(time.monotonic()-start)}s', flush=True)
        except BaseException:
            for task in tasks:
                task.cancel()
            raise
    if count != len(files) or {k: digest(v) for k, v in modules().items()} != checksums:
        raise ValueError('module count mismatch or sources changed during build')
    print('All project sources compiled. Replaying against external imports only.', flush=True)
    result = subprocess.run([lean, '--run', 'checks/ReplayProject.lean', 'Gap'], env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (dest / 'replay.log').write_bytes(result.stdout)
    report = result.stdout.decode('utf-8', errors='replace')
    seen = re.findall(r'^replayed (\S+) \d+\s*$', report, re.M)
    if result.returncode or sorted(seen) != sorted(files):
        raise RuntimeError(f'kernel replay failure\n{report[-1800:]}')
    print(report.rstrip().splitlines()[-1], flush=True)
    print(f'Fresh build and kernel replay verified {count} modules in {time.monotonic()-start:.1f}s.')


if __name__ == '__main__':
    main()
