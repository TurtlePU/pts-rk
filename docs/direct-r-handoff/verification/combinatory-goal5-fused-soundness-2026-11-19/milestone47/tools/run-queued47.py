from pathlib import Path
import os, sys, subprocess, json, shutil, time
b=Path('_build/consistency-fused-20261119');key='milestone47'
roots=sorted((b/'closure-final-roots.txt').read_text().split())
(b/(key+'-roots.txt')).write_text('\n'.join(roots)+'\n')
subprocess.run([sys.executable,str(b/'prepare.py'),*roots],env={**os.environ,'PARTIAL_WORKER_SNAPSHOT':key+'-workspace'},check=True)
m=b/'acceptance'/(key+'-metadata');m.mkdir(exist_ok=True)
for name in ['source-map','roots','audit-declarations']:shutil.copy2(b/(name+'.json'),m)
print('Frozen',key,len(roots),'roots; waiting for milestone46 build to avoid concurrent builds',flush=True)
p=b/'acceptance/milestone46-build.json'
while not p.exists():time.sleep(10)
assert json.loads(p.read_text())['exit']==0,'Milestone46 build failed; stop before further checking'
for stage in ['build','kernel']:subprocess.run([sys.executable,str(b/'run-stage.py'),key+'-'+stage,'FusedConsistencyAudit'],check=True)
subprocess.run([sys.executable,str(b/'check-milestone.py'),key],check=True)
