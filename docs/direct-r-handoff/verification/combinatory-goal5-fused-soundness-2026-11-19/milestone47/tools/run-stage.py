from pathlib import Path
import subprocess,sys,hashlib,json,datetime,os,time
base=Path.cwd()/'_build/consistency-fused-20261119'
stage=sys.argv[1]
out=base/'acceptance';out.mkdir(exist_ok=True)
env=os.environ.copy(); tool=Path.home()/'.local/share/pts-rk-ci'
env.update(PATH=str(tool/'bin')+':'+env['PATH'],OPAMROOT=str(tool/'opam'),OPAMSWITCH='pts-rk-ci')
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
pristine=stage.startswith('pristine')
ws=base/('pristine' if pristine else 'final-workspace' if stage.startswith('final') else 'workspace')
build=out/('pristine-build' if pristine else 'final-build' if stage.startswith('final') else 'fresh-build')
if stage.startswith('milestone'):
 key=stage.split('-')[0];ws=base/(key+'-workspace');build=out/(key+'-build')
if stage=='pristine-build':
 rev='723cf2ec61c737ae82ba33d2e7db44f650122b0e'
 paths=subprocess.check_output(['git','ls-tree','-r','--name-only',rev,'theories']).decode().splitlines()+['dune-project']
 for rel in paths:
  p=ws/rel;p.parent.mkdir(parents=True,exist_ok=True)
  p.write_bytes(subprocess.check_output(['git','show',rev+':'+rel]))
 (out/'pristine-sources.json').write_text(json.dumps({r:digest(ws/r) for r in paths},indent=2,sort_keys=True)+'\n')
mods=['Ranks'] if pristine else sys.argv[2:]
if stage.endswith('build'):
 if build.exists():sys.exit('Fresh directory already exists')
 targets=[('theories/' if pristine else 'theories/self_consistency/')+m+'.vo' for m in mods]
 cmd=['opam','exec','--','timeout',env.get('FUSED_BUILD_SECONDS','1200'),'dune','build','--root',str(ws),'--build-dir',str(build),'--no-buffer','--display=short','-j','6',*targets]
else:
 d=build/'default/theories';qs=['-Q',str(d),'PTSrk']
 if not pristine:
  for rel,lib in [('Interpretation_of_R','Interpretation_of_R'),('NormalizationComplexity','PTSrk.NormalizationComplexity'),('self_consistency','PTSrk.SelfConsistency')]:
   qs+=['-Q',str(d/rel),lib]
 cmd=['opam','exec','--','timeout','1200','rocq','check','-o','-bytecode-compiler','yes',*qs,*[('PTSrk.' if pristine else 'PTSrk.SelfConsistency.')+m for m in mods]]
r={'start':now(),'argv':cmd,'cwd':str(ws)}; t=time.monotonic()
with (out/(stage+'.log')).open('wb') as f:
 p=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,cwd=ws,env=env)
r.update(completion=now(),seconds=round(time.monotonic()-t,3),exit=p.returncode,log_sha256=digest(out/(stage+'.log')))
(out/(stage+'.json')).write_text(json.dumps(r,indent=2)+'\n');print(stage,r['exit'],r['seconds']);sys.exit(p.returncode)
