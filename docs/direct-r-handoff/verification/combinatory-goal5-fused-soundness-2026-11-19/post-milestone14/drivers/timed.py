from pathlib import Path
import subprocess,re,sys,os
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
d=Path(__file__).resolve().parent;r=Path('/Users/akuklev/air/pts-rk');s=r/'theories/self_consistency';base=r/'_build/consistency-fused-20261119/acceptance/milestone10-build/default/theories';old=base/'self_consistency'
x=Path.home()/'.local/share/pts-rk-ci';env=dict(os.environ,PATH=f"{x}/bin:{x}/opam/pts-rk-ci/bin:{os.environ['PATH']}",OPAMROOT=str(x/'opam'),OPAMSWITCH='pts-rk-ci')
line=['opam','exec','--','rocq','c','-time','-q','-Q',str(base),'PTSrk','-Q',str(base/'Interpretation_of_R'),'Interpretation_of_R','-Q',str(base/'NormalizationComplexity'),'PTSrk.NormalizationComplexity','-Q','.','PTSrk.SelfConsistency']
pre={};needs={}
def plan(n):
 if n in needs:return needs[n]
 canonical=s/f'{n}.v';staged=d/f'{n}.v';p=staged if n in sys.argv[1:] else canonical
 if not p.is_file():needs[n]=False;return False
 body=p.read_bytes(); ds=[]
 for li in re.findall(rb'From PTSrk\.SelfConsistency Require (?:Import|Export) ([^.]+?)\.',body,flags=re.S):ds+=li.decode().split()
 pre[n]={z for z in ds if plan(z)}
 needs[n]=bool(pre[n]) or not (old/f'{n}.vo').exists() or not (old/f'{n}.v').exists() or body!=(old/f'{n}.v').read_bytes()
 if needs[n] and (not staged.is_file() or body!=staged.read_bytes()): staged.write_bytes(body)
 return needs[n]
for a in sys.argv[1:]:plan(a)
todo={n for n in needs if needs[n]}; done=set(); running={}
for p in old.glob('*.vo'):
 local=d/p.name
 if p.stem not in todo and not local.exists(): local.symlink_to(p)
for n in todo:
 loc=d/(n+'.vo')
 if loc.is_symlink():loc.unlink()
def build(n):
 p=d/f'{n}.vo';inp=d/f'{n}.v'
 if p.is_file() and all(p.stat().st_mtime>(d/f'{q}.vo').stat().st_mtime for q in pre[n]) and p.stat().st_mtime>inp.stat().st_mtime: return 0
 print('checking',n,flush=True)
 with (d/f'{n}.log').open('wb') as f:return subprocess.call(line+[n+'.v'],stdout=f,stderr=subprocess.STDOUT,env=env,cwd=d)
print('pending candidates',len(todo),flush=True)
with ThreadPoolExecutor(max_workers=3) as ex:
 while todo or running:
  ready=sorted(n for n in todo if pre[n]<=done)
  for n in ready[:3-len(running)]:todo.remove(n);running[ex.submit(build,n)]=n
  completed,_=wait(set(running),return_when=FIRST_COMPLETED)
  for f in completed:
   n=running.pop(f)
   if f.result()!=0: print((d/f'{n}.log').read_text()[-3500:],flush=True);sys.exit(1)
   done.add(n)
