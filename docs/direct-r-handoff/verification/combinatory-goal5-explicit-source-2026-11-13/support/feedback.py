from pathlib import Path
import datetime,hashlib,json,os,re,shlex,shutil,subprocess,sys,time
R=Path('/Users/akuklev/air/pts-rk');W=R/'_build/consistency-stage1-20261113'
label,module=sys.argv[1:];D=W/'checks'/label;D.mkdir(parents=True,exist_ok=False)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
def dump(p,x):
 temporary=p.with_name(p.name+'.'+str(os.getpid())+'.tmp')
 temporary.write_text(json.dumps(x,indent=2)+'\n');os.replace(temporary,p)
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
base=read(W/'baseline/proofs.json');assert all(sha(R/f)==h for f,h in base.items())
libs=[('theories','PTSrk'),('theories/Interpretation_of_R','Interpretation_of_R'),('theories/NormalizationComplexity','PTSrk.NormalizationComplexity'),('theories/self_consistency','PTSrk.SelfConsistency')]
warm=Path(os.environ.get('NATIVE_WARM_ROOT',str(W/'warm')))
S=warm/'workspace';B=warm/'build';E=warm/'seed'
source=R/'theories/self_consistency'/f'{module}.v';rel=str(source.relative_to(R));shutil.copyfile(source,D/source.name)
pool={}
for name in ['positive-substitution-20261108','positive-joint-resources-20261108']:
 A=R/'_build'/name/'audit';assert read(A/'final.json')['accepted']
 objects=read(A/'compiled-objects.json');sources=read(A/'compiled-sources.json')
 for f,h in sources.items():
  if not f.startswith('theories/') or f==rel or f in pool:continue
  obj=str(Path(f).with_suffix('.vo'));src=A/'fresh-build/default'/f;vo=src.with_suffix('.vo')
  assert sha(R/f)==h==sha(src) and sha(vo)==objects[obj]
  pool[f]={'source_sha256':h,'vo_sha256':objects[obj],'source':str(src),'vo':str(vo),'accepted_gate':str(A),'acceptance_sha256':sha(A/'final.json')}
# The prior focused application result is a checked current-source dependency.
extra=[]
for result_path in sorted((W/'checks').glob('*/result.json')):
 row=read(result_path)
 if row.get('exit')==0 and row.get('object_sha256'):
  extra.append((Path(row.get('build_directory',str(W/'warm/build')))/'default',result_path.parent.name,row['module']))
for cache,lab,mod in extra:
 f='theories/self_consistency/'+mod+'.v'
 if f==rel:continue
 result=W/'checks'/lab/'result.json';meta=read(result)
 src=cache/f;vo=src.with_suffix('.vo')
 pointer=result.parent/'retained-object.json'
 if pointer.exists():
  saved=read(pointer);src=Path(saved['source']);vo=Path(saved['object'])
 if not src.exists() or not vo.exists() or sha(src)!=sha(R/f):continue
 assert meta['exit']==0 and meta['source_sha256']==sha(src)
 if meta.get('object_sha256'):assert meta['object_sha256']==sha(vo)
 if not pointer.exists():
  kept=W/'feedback-objects'/sha(vo);kept.mkdir(parents=True,exist_ok=True)
  temporary=kept/(vo.name+'.'+str(os.getpid())+'.tmp')
  shutil.copyfile(vo,temporary);assert sha(temporary)==sha(vo);os.replace(temporary,kept/vo.name)
  saved={'source':str(result.parent/(mod+'.v')),'object':str(kept/vo.name),'source_sha256':sha(src),'object_sha256':sha(vo)}
  assert sha(Path(saved['source']))==sha(src);dump(pointer,saved)
  src=Path(saved['source']);vo=Path(saved['object'])
 pool[f]={'source_sha256':sha(src),'vo_sha256':sha(vo),'source':str(src),'vo':str(vo),'focused_result':str(result),'result_sha256':sha(result)}
env=os.environ.copy();tool=Path.home()/'.local/share/pts-rk-ci'
env.update(PATH=str(tool/'bin')+':'+env['PATH'],OPAMROOT=str(tool/'opam'),OPAMSWITCH='pts-rk-ci',PTSRK_DEV_BUILD_DIR=str(B),PTSRK_DEV_LOG_DIR=str(W/'warm/driver-logs'),DIRECT_R_STAGE_SECONDS=os.environ.get('NATIVE_CHECK_SECONDS','3600'),DIRECT_R_JOBS='1')
graph={}
for parent in sorted({str(Path(f).parent)for f in set(pool)|{rel}}):
 names=sorted(f for f in set(pool)|{rel}if str(Path(f).parent)==parent)
 q=sum((['-R'if d==parent else '-Q',d,l]for d,l in libs),[])
 cmd=['opam','exec','--','rocq','dep',*q,*names];start=now();tick=time.monotonic()
 res=subprocess.run(cmd,cwd=R,env=env,text=True,capture_output=True)
 prefix='dependencies-'+parent.replace('/','-');(D/(prefix+'.stdout')).write_text(res.stdout);(D/(prefix+'.stderr')).write_text(res.stderr)
 dump(D/(prefix+'.json'),{'argv':cmd,'start':start,'exit':res.returncode,'seconds':time.monotonic()-tick});assert res.returncode==0 and not res.stderr.strip(),res.stderr
 for line in res.stdout.replace('\\\n',' ').splitlines():
  lhs,sep,rhs=line.partition(':')
  targets=[x for x in shlex.split(lhs)if x.endswith('.vo')]
  if not sep or not targets:continue
  f=str(Path(targets[0]).with_suffix('.v'));deps=[]
  for x in shlex.split(rhs):
   if not x.endswith('.vo'):continue
   p=Path(x)
   if p.is_absolute():
    try:p=p.relative_to(R)
    except ValueError:continue
   assert str(p).startswith('theories/'),x
   deps.append(str(p.with_suffix('.v')))
  graph[f]=deps
closure=set();active=set()
def visit(f):
 assert f in graph,('missing dependency',f)
 if f in closure:return
 assert f not in active;active.add(f)
 for dep in graph[f]:visit(dep)
 active.remove(f);closure.add(f)
visit(rel);needed=closure-{rel};assert needed<=pool.keys(),needed-pool.keys()
inputs={f:pool[f]for f in sorted(needed)};dump(D/'closure.json',inputs)
for f,row in inputs.items():
 dest=E/f;dest.parent.mkdir(parents=True,exist_ok=True)
 shutil.copyfile(row['source'],dest);shutil.copyfile(row['vo'],dest.with_suffix('.vo'))
folder=S/'theories/self_consistency';folder.mkdir(parents=True,exist_ok=True)
shutil.copyfile(source,folder/source.name);shutil.copyfile(R/'dune-project',S/'dune-project')
(S/'tools').mkdir(exist_ok=True);shutil.copyfile(R/'tools/check-rocq-dev.sh',S/'tools/check-rocq-dev.sh')
q=sum((['-Q',str(E/d),l]for d,l in libs if(E/d).exists()),[])+['-Q','.','PTSrk.SelfConsistency']
compiler=['rocq','c','-time',*q,source.name];deps=[source.name]+[str((E/f).with_suffix('.vo'))for f in inputs]
quote=lambda x:json.dumps(str(x))
(folder/'dune').write_text('(rule (targets '+module+'.vo) (deps '+' '.join(map(quote,deps))+') (action (run '+' '.join(map(quote,compiler))+')))\n')
versions=W/'script-versions';versions.mkdir(exist_ok=True)
for p in [Path(__file__),folder/'dune']:
 dest=versions/(sha(p)+('.py'if p.suffix=='.py'else '.dune.txt'))
 if not dest.exists():shutil.copyfile(p,dest)
cmd=['bash',str(S/'tools/check-rocq-dev.sh'),'theories/self_consistency/'+module+'.vo'];start=now();tick=time.monotonic()
dump(D/'command.json',{'argv':cmd,'cwd':str(S),'compiler_argv':compiler,'env':{k:env[k]for k in ['PTSRK_DEV_BUILD_DIR','PTSRK_DEV_LOG_DIR','DIRECT_R_STAGE_SECONDS','DIRECT_R_JOBS']},'start':start,'runner_sha256':sha(Path(__file__)),'source_sha256':sha(source),'dependency_count':len(inputs),'feedback_only':True})
with(D/'log').open('w')as log:res=subprocess.run(cmd,cwd=S,env=env,stdout=log,stderr=subprocess.STDOUT)
obj=B/'default/theories/self_consistency'/f'{module}.vo'
result={'exit':res.returncode,'seconds':time.monotonic()-tick,'completion':now(),'module':module,'source_sha256':sha(source),'build_directory':str(B),'object_sha256':sha(obj)if res.returncode==0 else None,'prior_proofs_preserved':all(sha(R/f)==h for f,h in base.items())}
assert sha(source)==sha(D/source.name)
assert all(sha(R/f)==sha(E/f)==row['source_sha256']and sha((E/f).with_suffix('.vo'))==row['vo_sha256']for f,row in inputs.items())
dump(D/'result.json',result);print(json.dumps(result));print('\n'.join(x for x in(D/'log').read_text().splitlines()if len(x)<600)[-2200:]);sys.exit(res.returncode)
