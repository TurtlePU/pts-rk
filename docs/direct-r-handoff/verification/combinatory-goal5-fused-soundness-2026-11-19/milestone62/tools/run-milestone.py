from pathlib import Path
import os,subprocess,sys,json,shutil
b=Path('_build/consistency-fused-20261119');k=sys.argv[1];exclude=set(sys.argv[2:]);base=set(json.loads((b/'baseline.json').read_text()))
roots=sorted(p.stem for p in Path('theories/self_consistency').glob('*.v') if str(p) not in base and p.stem not in exclude)
if os.environ.get('FUSED_ROOTS_FILE'):roots=sorted(Path(os.environ['FUSED_ROOTS_FILE']).read_text().split())
(b/(k+'-roots.txt')).write_text('\n'.join(roots)+'\n')
subprocess.run([sys.executable,str(b/'prepare.py'),*roots],env={**os.environ,'PARTIAL_WORKER_SNAPSHOT':k+'-workspace'},check=True)
d=b/'acceptance'/(k+'-metadata');d.mkdir(exist_ok=True)
for n in ['source-map','roots','audit-declarations']:shutil.copy2(b/(n+'.json'),d)
for s in ['build','kernel']:subprocess.run([sys.executable,str(b/'run-stage.py'),k+'-'+s,'FusedConsistencyAudit'],check=True)
subprocess.run([sys.executable,str(b/'check-milestone.py'),k],check=True)
