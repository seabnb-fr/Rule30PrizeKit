"""Rebuild branch targets and check every named public theorem against Lean 4."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / 'lean'
NAMES = (HERE / 'modules.txt').read_text().split()
MODULES = ['Ruliology.CellularAutomata.' + name for name in NAMES]
SOURCES = [LEAN / (m.replace('.', '/') + '.lean') for m in MODULES]
EXTRA = HERE.parent / 'Rule30ResetTailObstruction.lean'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def public_names(path):
    # All listed modules declare public theorems on lines starting with theorem.
    # Nested namespace lines are accumulated and closed by a matching end.
    stack = []
    for line in path.read_text().splitlines():
        if line.startswith('namespace '):
            stack.append(line.split()[1])
        elif line.startswith('end ') and stack and line.split()[1] == stack[-1]:
            stack.pop()
        if line.startswith(('theorem ', 'lemma ')):
            yield '.'.join(stack + [line.split()[1]])


def audit(src, path, expected, report):
    path.write_text(src)
    result = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=LEAN,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise SystemExit(result.stdout)
    found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
    checked = {name for name, _ in found}
    checked.update(re.findall(r"'([^']+)' does not depend on any axioms", result.stdout))
    if checked != set(expected):
        raise SystemExit('Unexpected or missing reports: ' + str(checked ^ set(expected)))
    used = {a.strip() for _, group in found for a in group.split(',') if a.strip()}
    if used - ALLOWED:
        raise SystemExit('Additional axioms: ' + str(used - ALLOWED))
    print(path.name, len(checked), 'theorems. Axioms:', sorted(used))
    report.append(result.stdout)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--fresh', action='store_true', help='also elaborate each source again')
    parser.add_argument('--report', type=Path, help='save exact signatures and axiom lists')
    args = parser.parse_args()
    os.environ.setdefault('LEAN_NUM_THREADS', '1')
    subprocess.run(['lake', 'build', *MODULES], cwd=LEAN, check=True)
    if args.fresh:
        for path in SOURCES:
            subprocess.run(['lake', 'env', 'lean', str(path)], cwd=LEAN, check=True)
    report = []
    with tempfile.TemporaryDirectory() as tmp:
        for filename, sources, header in [
            ('Branch.lean', SOURCES, ''.join('import ' + m + '\n' for m in MODULES)),
            ('Tail.lean', [EXTRA], EXTRA.read_text() + '\n')]:
            names = [name for path in sources for name in public_names(path)]
            src = header + ''.join(f'#check {n}\n#print axioms {n}\n' for n in names)
            audit(src, Path(tmp) / filename, names, report)
    if args.report:
        args.report.write_text('\n'.join(report))


if __name__ == '__main__':
    main()
