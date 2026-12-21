"""Read parsed metadata from stdin. Verify attribution fields and theorem inventory."""
import json, re, sys
from pathlib import Path

def require(ok, reason):
    if not ok:
        raise SystemExit(reason)

data = json.load(sys.stdin)
cfg = json.loads(Path('comparator.json').read_text())
project = data['project']
require(data['version']=='v0.4' and project['license']=='Apache-2.0','version or license')
require(project['authors'] and project['responsible_maintainers'],'missing project credit')
require(Path('ABSTRACT.md').read_text().strip() == '# '+project['name']+'\n\n'+project['description'], 'abstract differs from registry abstract')
require(data['review']['status'] and data['automation']['methods'],'review or automation missing')
require(all(x['type'] in {'paper','other','book','folklore','web discussion'} and x['relationship'] in {'formalizes','adapts','independently-proves','background','other'} for x in data['sources']), 'source type or relationship')
require(any(x['relationship'] in {'formalizes','adapts','independently-proves'} for x in data['sources']), 'missing substantive source')
ns = data['alignment']['namespace']+'.'
rows = data['alignment']['statements']
require([row['lean'] for row in rows] == cfg['theorem_names'], 'alignment mismatch')
ch = Path('Challenge.lean').read_text()
require(len(ch.encode())<=102400 and len(ch.splitlines())<=1000,'Challenge length')
for key,kind,num in [('theorem_names','theorem',20),('definition_names','def',6)]:
    names = [ns+n for n in re.findall('^'+kind+r' (\w+)',ch,re.M)]
    require(len(set(names))==len(names)==num and names==cfg[key],key)
for r in rows:
    src=Path(r['module'].replace('.','/')+'.lean').read_text()
    require(re.search(r'^theorem '+re.escape(r['lean'].split('.')[-1])+r'\b',src,re.M), r['lean'])
require(ch.count('by sorry')==20, 'unexpected statement holes')
for p in Path('.').rglob('*.lean'):
    if p.name=='Challenge.lean' or '.lake' in p.parts or '.git' in p.parts:
        continue
    code = re.sub(r'/-.*?-/|--[^\n]*', '', p.read_text(), flags=re.S)
    require(not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|extern|implemented_by)\b',code),str(p))
print('Publication checks passed for 20 theorems, 6 definitions and the registry abstract.')
