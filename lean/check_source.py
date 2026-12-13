"""Static source hygiene only. Deliberately never invokes Lean, Lake or a prover."""
from collections import Counter
from pathlib import Path
import re
if not __debug__:
    raise SystemExit("Assertions are required; rerun without -O or -OO.")
root=Path(__file__).resolve().parent
deps={
    'Area': set(), 'Geometry': {'Area'}, 'Envelope': {'Geometry'},
    'Marking': {'Envelope'}, 'Aggregate': {'Marking'},
    'Lower': {'Area'}, 'Sharpness': {'Lower'}, 'Witness': {'Sharpness'}, 'Law': {'Aggregate'},
}
allowed={
    'Mathlib.Algebra.Order.Archimedean.Real.Basic',
    'Mathlib.Tactic.Linarith','Mathlib.Tactic.Ring','Mathlib.Tactic.NormNum',
    'Mathlib.Analysis.Real.Sqrt','Mathlib.Algebra.Order.BigOperators.Group.Finset',
    'Mathlib.Data.Finset.Card',
}
assert (root/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.33.1'
assert 'rev = "v4.33.1"' in (root/'lakefile.toml').read_text()
assert (root/'Disclosure.lean').read_text().splitlines()==[
    'import Disclosure.Law','import Disclosure.Witness']
assert {x.stem for x in (root/'Disclosure').glob('*.lean')}==set(deps)
assert not list((root/'Disclosure').glob('*.olean'))
def clean(s):
    s=re.sub(r'/-.*?-/','',s,flags=re.S)
    return re.sub(r'--[^\n]*','',s)
banned=r'\b(sorry|admit|axiom|opaque|unsafe|partial|extern|implemented_by|native_decide|sorryAx|set_option|run_tac|elab|macro|initialize|syntax)\b|#(eval|check|reduce)|\bby\?'
names=[]; done=set(); external=set(); blocks=Counter()
pairs=dict(zip('([{⟨',' )]}⟩'.strip()))
for mod,want in deps.items():
    source=clean((root/'Disclosure'/(mod+'.lean')).read_text())
    assert not re.search(banned,source),mod
    imports=re.findall(r'^import ([\w.]+)$',source,re.M)
    ext={i for i in imports if i.startswith('Mathlib.')}
    own={i.removeprefix('Disclosure.') for i in imports if i.startswith('Disclosure.')}
    assert len(ext)+len(own)==len(imports)
    assert ext<=allowed and own==want and own<=done,(mod,own)
    done.add(mod);external.update(ext)
    stack=[]
    for c in source:
        if c in pairs: stack.append(pairs[c])
        if c in pairs.values(): assert stack and c==stack.pop(),(mod,c)
    assert not stack,mod
    ns=[]
    for line in source.splitlines():
        if line.startswith('namespace '):ns.append(line.split()[1])
        if line.startswith('end '):assert ns.pop()==line.split()[1]
        m=re.match(r'^theorem (\w+)',line)
        if m:
            names.append('.'.join(ns+[m[1]]))
            blocks[mod]+=1
    assert ns==[]
assert len(set(names))==len(names)
assert external==allowed
audit=(root/'Audit.lean').read_text().splitlines()
assert audit==['import Disclosure','']+['#print axioms '+s for s in names]
print('Modules and theorem declarations:',dict(blocks))
print('DAG and delimiters: OK. Explicit proof-hole and escape-token scan: clear.')
print('Audit probe names matched:',len(names))
print('Static checks only: not elaboration, kernel replay or an axiom report.')
