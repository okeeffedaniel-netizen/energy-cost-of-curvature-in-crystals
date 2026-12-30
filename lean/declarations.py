"""Check module coverage and record explicit named source declarations."""
from pathlib import Path
import re, csv
from collections import Counter

root = Path(__file__).resolve().parent
out = root/'evidence'
modules = sorted((root/'CrystalLean').glob('*.lean'))
imports = (root/'CrystalLean.lean').read_text()
audit = (out/'axioms.txt').read_text()
replay = (out/'replay.txt').read_text()
assert 'PASS. No new axioms' in audit
decls = []
for p in modules:
    mod = 'CrystalLean.' + p.stem
    assert ('public import ' + mod + '\n') in imports, mod
    assert mod in replay, ('module missing from replay',mod)
    stack = []
    for i,line in enumerate(p.read_text().splitlines(),1):
        if line.startswith('namespace '):
            stack.append(line.split()[1])
        elif re.match(r'^(?:noncomputable )?section(?:\s|$)',line):
            stack.append('')
        elif re.match(r'^end(?: |$)',line) and stack:
            stack.pop()
        m = re.match(r'^(?:@\[[^]]+\]\s+)?(private )?(?:protected )?(?:lemma|theorem)\s+(\S+)',line)
        if not m:
            continue
        scope = 'private' if m[1] else 'public'
        name = '.'.join(x for x in stack + [m[2]] if x)
        if scope=='public':
            assert '\n'+name+'  #[' in '\n'+audit, ('missing from audit',name)
        decls.append([p.name,i,scope,name])
with (out/'declarations.csv').open('w',encoding='utf-8',newline='') as f:
    w = csv.writer(f)
    w.writerow(['Source file','Line','Visibility','Source theorem or lemma'])
    w.writerows(decls)
print(len(modules),'modules.',len(decls),'explicit theorems or lemmas.',dict(Counter(d[2] for d in decls)))

