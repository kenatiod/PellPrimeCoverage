import json,re
from pathlib import Path
names=json.loads(Path('comparator.json').read_text())['theorem_names']
raw=Path('audit.log').read_text()
matches=re.findall(r"^'([^'\n]+)' depends on axioms: \[([^\]]+)\]",raw,re.M)
if [n for n,a in matches] != names or len(names)!=20 or 'sorryAx' in raw:
    raise ValueError("incomplete or unexpected report")
for n,a in matches:
    if not {v.strip() for v in a.split(',')} <= {'Quot.sound','Classical.choice','propext'}:
        raise ValueError((n,a))
print('All 20 frozen theorems checked against the three-axiom policy')
