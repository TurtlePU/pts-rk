from pathlib import Path
import json,hashlib,gzip,shutil,sys
b=Path('_build/consistency-fused-20261119');a=b/'acceptance';n=sys.argv[1];d=Path('docs/direct-r-handoff/verification/combinatory-goal5-fused-soundness-2026-11-19')/n;d.mkdir(exist_ok=True);m=a/(n+'-metadata')
read=lambda p:json.loads(p.read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for s in ('build','kernel'):
 r=read(a/(n+'-'+s+'.json'));p=a/(n+'-'+s+'.log');assert r['exit']==0 and sha(p)==r['log_sha256'];shutil.copyfile(a/(n+'-'+s+'.json'),d/(n+'-'+s+'.json'))
 with gzip.open(d/(n+'-'+s+'.log.gz'),'wb') as f:f.write(p.read_bytes())
for f in m.iterdir():shutil.copyfile(f,d/f.name)
log=(a/(n+'-build.log')).read_text();decl=read(m/'audit-declarations.json')
for r in decl:assert log.count('BEGIN '+r+'\nClosed under the global context\nEND '+r+'\n')==1,r
src=read(m/'source-map.json');root=a/(n+'-build/default');ws=b/(n+'-workspace')
for f,h in src.items():assert sha(root/f)==sha(ws/f)==h and (root/f).with_suffix('.vo').exists(),f
def ctx(p):
 t=p.read_text();assert 'Modules were successfully checked' in t and '* Theory: Set is predicative' in t;return t[t.rindex('* Theory: Set is predicative'):].strip()
assert ctx(a/(n+'-kernel.log'))==ctx(a/'pristine-kernel.log')
res={'canonical_sources':len(src),'objects':sum(1 for _ in root.rglob('*.vo')),'modules':len(read(m/'roots.json')),'closed':len(decl),'recursive_context_identical':True}
assert res['objects']==len(src)+1
(d/'results.json').write_text(json.dumps(res,indent=2)+'\n');print(res)
