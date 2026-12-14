from pathlib import Path
import sys,subprocess,json,re,os
base=Path('_build/consistency-fused-20261119')
extra=sys.argv[1:] 
roots=sorted(extra)
assert roots and len(set(roots))==len(roots)
subprocess.run([sys.executable,str(base/'snapshot.py'),*roots],check=True)
sub=Path('theories/self_consistency')
p=base/os.environ.get('PARTIAL_WORKER_SNAPSHOT','workspace')/sub
declarations=[m for r in roots for m in re.findall(r'^Print Assumptions ([\w.]+)\.',(sub/(r+'.v')).read_text(),re.M)]
audit='FusedConsistencyAudit'
defs=''.join('Goal True. idtac "BEGIN '+m+'". Abort.\nPrint Assumptions '+m+'.\nGoal True. idtac "END '+m+'". Abort.\n' for m in declarations)
(p/(audit+'.v')).write_text('From PTSrk.SelfConsistency Require Import '+' '.join(roots)+'.\n'+defs)
manifest=p/'dune'
manifest.write_text(manifest.read_text().replace('(modules ','(modules '+audit+' '))
(base/'audit-declarations.json').write_text(json.dumps(declarations,indent=2)+'\n')
(base/'roots.json').write_text(json.dumps(roots,indent=2)+'\n')
