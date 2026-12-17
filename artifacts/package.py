"""Export separate review archives from explicit dependency roots, without git metadata."""
import argparse
import ast
import hashlib
from pathlib import Path
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

from verify import ROOT, SUITES

ROOTS = {
    "01": "Threshold Tight SaturationExact OneChange JointThreshold TwoNew BiFreeze CrownCycle Cohesive Transfer",
    "02": "FiberRank FiberCount FiberTags OverlapCharge OverlapPrefix OverlapRepair OverlapSelect OverlapTree MaskedPairs MaskedTree RankStream BlockTail MaskWeight MaskDigits",
    "03": "IntervalPeel BandPeel",
    "04": "CoreForest ForestLoss ForestLift ForestProbes ChainDepth ChainGuard ChainChoice ChainModel ChainGame",
    "05": "BlendCover BlendUnit BlendPairs BlendFlow BlendFeedback BlendScale BlendFreeze",
    "06": "ProbeBlocks ProbeCount ProbeRanks ProbeFaces",
}


def closure(pending, sources, imports):
    found = {}
    while pending:
        name = pending.pop()
        if name in found:
            continue
        path = sources[name]
        found[name] = path
        pending.extend(x for x in imports(path.read_text()) if x in sources)
    return found


def python_imports(text):
    for node in ast.walk(ast.parse(text)):
        if isinstance(node, ast.ImportFrom):
            yield node.module
        if isinstance(node, ast.Import):
            yield from (item.name for item in node.names)


def bundle(key, output):
    scripts = ['check_' + stem for stem in SUITES[key].split()]
    roots = scripts + (['bench_interval'] if key == '03' else [])
    py = closure(roots, {p.stem: p for p in ROOT.glob('scripts/*.py')}, python_imports)
    targets = ROOTS[key].split()
    lean = closure(targets.copy(), {p.stem: p for p in ROOT.glob('Lean/*/*.lean')},
                   lambda s: re.findall(r'^import (\w+)', s, re.M))
    namespaces = {ns for target in targets for ns in
                  re.findall(r'^namespace (\w+)', lean[target].read_text(), re.M)}
    declarations = [line for line in (ROOT/'Audit.lean').read_text().splitlines()
                    if line.startswith('#print axioms ') and line.split()[2].split('.')[0] in namespaces]
    assert declarations
    files = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in [*py.values(), *lean.values(), ROOT/'lean-toolchain']}
    files['Audit.lean'] = ('\n'.join(['import '+t for t in targets] + declarations)+'\n').encode()
    lake = ['name = "Review"', 'defaultTargets = ['+', '.join(f'"{t}"' for t in sorted(lean))+']']
    for name, path in sorted(lean.items()):
        lake.extend(['[[lean_lib]]', f'name = "{name}"', f'srcDir = "{path.parent.relative_to(ROOT).as_posix()}"'])
    files['lakefile.toml'] = ('\n'.join(lake)+'\n').encode()
    audit = (ROOT/'scripts/check.sh').read_text().replace(' scripts/*.lean', '')
    files['scripts/check.sh'] = audit.encode()
    commands = ['python3 -B scripts/'+stem+'.py' for stem in scripts]
    files['run.sh'] = ('set -eu\ncd "$(dirname "$0")"\n'+'\n'.join(commands)+'\n').encode()
    guide = f"""# Reproduction instructions

Run in the extracted directory on Linux with Bash, Python 3.11+ and Lean 4.19.0 with Lake.
Python uses only the standard library. Keep Python assertions enabled.

```sh
sha256sum -c SHA256SUMS
bash run.sh
bash scripts/check.sh
```

The first script runs finite examples and regression checks. The second builds
{len(lean)} local Lean modules and audits {len(declarations)} selected declarations.
The final line should report PASS with that declaration count. Exact declarations
are listed in Audit.lean. Entry modules include {', '.join(targets)}.
The permitted dependencies are propext, Classical.choice and Quot.sound.
A clean Lean installation may first need the version specified in lean-toolchain.
No external datasets or library checkouts are used.

Successful reproduction checks these finite claims. It does not certify the
entire manuscript, its asymptotic arguments or novelty. The scripts used are

```sh
{chr(10).join(commands)}
```
"""
    if key == "03":
        guide += "\nRun `python3 -B scripts/bench_interval.py` for the repeated-triangle table. Times vary by machine.\n"
    files['README.md'] = guide.encode()
    for path, data in files.items():
        if re.search(rb'(?i)github\.com|/root/|EdwardTex|tianax|HKUST|CohesiveSeparation|[\w.]+@[\w.]+\.\w+', data):
            raise ValueError(f"Review identifiers in {path} before exporting")
    files['SHA256SUMS'] = ''.join(f'{hashlib.sha256(data).hexdigest()}  {path}\n'
                                for path, data in sorted(files.items())).encode()
    with ZipFile(output / f'review-{key}.zip', 'w') as archive:
        for path, data in sorted(files.items()):
            archive.writestr(ZipInfo(path), data, compress_type=ZIP_DEFLATED)
    print(key, len(py), 'Python files,', len(lean), 'Lean modules,', len(declarations), 'declarations')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--paper", choices=ROOTS)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for key in ([args.paper] if args.paper else ROOTS):
        bundle(key, args.output)
