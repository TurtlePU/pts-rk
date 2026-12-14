"""Bounded feedback only: original compiler rules, external exact warm objects.
No fresh audit is performed. No old proof, live Dune or acceptance cache changes.
"""
from pathlib import Path
import argparse,hashlib,json,datetime,shutil,subprocess,os,time,re
ROOT=Path('/Users/akuklev/air/pts-rk');BASE=ROOT/'_build/resource-source-subst-20261106';HERE=BASE/'feedback'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
def dump(p,x):p.write_text(json.dumps(x,indent=2)+'\n')
p=argparse.ArgumentParser();p.add_argument('worker');p.add_argument('label');p.add_argument('module');p.add_argument('--cache',action='append',default=[]);p.add_argument('--seconds',type=int,default=180);p.add_argument('--prepare-only',action='store_true');a=p.parse_args()
assert all(re.fullmatch(r'[A-Za-z0-9_-]+',x)for x in[a.worker,a.label,a.module]);assert a.seconds>0
W=BASE/a.worker;S=W/'workspace';B=W/'build';E=W/'seed';stage=W/'checks'/a.label
stage.mkdir(parents=True,exist_ok=False)
prior=json.loads((BASE/'prior-proofs.json').read_text());assert len(prior)==1808
for rel,h in prior.items():assert sha(ROOT/rel)==h
source=ROOT/'theories/self_consistency'/(a.module+'.v');target_rel=str(source.relative_to(ROOT));assert source.exists() and target_rel not in prior
seed_manifest=json.loads((HERE/'warm-seed.json').read_text());inputs={}
# Private immutable-version seed. Existing owner-checked additions can be supplied
# explicitly; the worker's successful earlier objects are reused only at live bytes.
caches=[HERE/'warm-seed']+([E]if E.exists()else[])
for arg in a.cache:
 cache=Path(arg).resolve()
 # Dune may garbage-collect previous candidate targets on a target switch.
 # A sibling worker seed retains those exact checked source/object pairs.
 if cache.name=='default'and cache.parent.name=='build':
  peer_seed=cache.parent.parent/'seed'
  if peer_seed.exists():caches.append(peer_seed)
 caches.append(cache)
if(B/'default/theories').exists():caches.append(B/'default')
for cache in caches:
 for vo in sorted((cache/'theories').rglob('*.vo')):
  src=vo.with_suffix('.v');rel=str(src.relative_to(cache));live=ROOT/rel
  if rel==target_rel:continue
  assert src.exists() and live.exists(),('missing paired source',str(vo))
  if sha(src)!=sha(live):raise AssertionError(('cache source differs from live',rel,str(cache)))
  h=sha(src);vh=sha(vo)
  if rel in inputs:
   assert inputs[rel]['source_sha256']==h;continue
  dest=E/rel;dest.parent.mkdir(parents=True,exist_ok=True)
  if src.resolve()!=dest.resolve():shutil.copyfile(src,dest)
  if vo.resolve()!=dest.with_suffix('.vo').resolve():shutil.copyfile(vo,dest.with_suffix('.vo'))
  inputs[rel]={'source_sha256':h,'vo_sha256':vh,'source':str(src),'vo':str(vo)}
# Workspace holds only the candidate .v, Dune configuration, and the unchanged
# pinned feedback driver. Old dependencies are external .vo inputs, never rules.
folder=S/'theories/self_consistency';folder.mkdir(parents=True,exist_ok=True)
shutil.copyfile(source,folder/source.name)
shutil.copyfile(ROOT/'dune-project',S/'dune-project')
(S/'tools').mkdir(exist_ok=True);shutil.copyfile(ROOT/'tools/check-rocq-dev.sh',S/'tools/check-rocq-dev.sh')
q=[]
for rel,lib in [('theories','PTSrk'),('theories/Interpretation_of_R','Interpretation_of_R'),('theories/NormalizationComplexity','PTSrk.NormalizationComplexity'),('theories/CombinatoryLogic-rk','PTSrk.Combinatory'),('theories/self_consistency','PTSrk.SelfConsistency')]:
 if(E/rel).exists():q+=['-Q',str(E/rel),lib]
q+=['-Q','.','PTSrk.SelfConsistency']
compiler=['rocq','c','-time',*q,source.name]
quote=lambda s:json.dumps(str(s))
deps=[source.name]+[str((E/rel).with_suffix('.vo'))for rel in inputs]
dune='(rule\n (targets '+a.module+'.vo)\n (deps '+' '.join(map(quote,deps))+')\n (action (run '+' '.join(map(quote,compiler))+')))\n'
(folder/'dune').write_text(dune)
# Capture exact version/config bytes without discoverable durable projects.
for src,name in [(source,source.name+'.snapshot'),(folder/'dune','dune.snapshot'),(S/'dune-project','dune-project.snapshot'),(Path(__file__),'check.py.snapshot'),(S/'tools/check-rocq-dev.sh','check-rocq-dev.sh.snapshot')]:
 ver=W/'versions'/sha(src);ver.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,ver/name)
h=sha(source);dump(stage/'inputs.json',{'candidate':{target_rel:h},'warm_objects':inputs,'compiler_argv':compiler,'source_only_workspace':str(S),'external_feedback_seed':str(E),'no_fresh_claim':True})
env=os.environ.copy();env.update(PATH='/Users/akuklev/.local/share/pts-rk-ci/bin:'+env['PATH'],OPAMROOT='/Users/akuklev/.local/share/pts-rk-ci/opam',OPAMSWITCH='pts-rk-ci',PTSRK_DEV_BUILD_DIR=str(B),PTSRK_DEV_LOG_DIR=str(W/'driver-logs'),DIRECT_R_STAGE_SECONDS=str(a.seconds),DIRECT_R_JOBS='1')
cmd=['bash',str(S/'tools/check-rocq-dev.sh'),'theories/self_consistency/'+a.module+'.vo']
meta={'start':now(),'argv':cmd,'cwd':str(ROOT),'source_sha256':h,'helper_sha256':sha(Path(__file__)),'seconds_limit':a.seconds,'environment':{k:env[k]for k in['PTSRK_DEV_BUILD_DIR','PTSRK_DEV_LOG_DIR','DIRECT_R_STAGE_SECONDS','DIRECT_R_JOBS']},'feedback_only':True}
dump(stage/'command.json',meta)
if a.prepare_only:
 print(json.dumps({'prepared':str(stage),'command':cmd,'proof_checker_launched':False}));raise SystemExit(0)
versions=[]
for vcmd in [['opam','exec','--','rocq','-v'],['opam','exec','--','dune','--version'],['opam','exec','--','ocamlc','-version']]:
 v=subprocess.run(vcmd,cwd=ROOT,env=env,text=True,capture_output=True);assert v.returncode==0;versions.append({'argv':vcmd,'stdout':v.stdout,'stderr':v.stderr})
dump(stage/'versions.json',versions);t=time.monotonic()
with(stage/'output.log').open('x')as log:r=subprocess.run(cmd,cwd=ROOT,env=env,stdout=log,stderr=subprocess.STDOUT)
meta.update(completion=now(),seconds=time.monotonic()-t,exit=r.returncode)
try:
 assert sha(source)==h
 for rel,x in inputs.items():assert sha(ROOT/rel)==x['source_sha256']==sha(E/rel) and sha((E/rel).with_suffix('.vo'))==x['vo_sha256']
 for rel,x in prior.items():assert sha(ROOT/rel)==x
 meta['postcheck']='pass'
 if r.returncode==0:
  vo=B/'default/theories/self_consistency'/(a.module+'.vo');assert vo.exists()
  meta['compiled_vo_sha256']=sha(vo)
except Exception as exc:meta.update(postcheck='fail',postcheck_error=repr(exc))
dump(stage/'result.json',meta);print(json.dumps(meta,indent=2));print((stage/'output.log').read_text()[-5000:])
raise SystemExit(r.returncode or(0 if meta['postcheck']=='pass'else 1))
