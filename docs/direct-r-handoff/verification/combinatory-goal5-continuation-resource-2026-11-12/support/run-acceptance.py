from pathlib import Path
import datetime,hashlib,json,os,subprocess,sys,time
R=Path('/Users/akuklev/air/pts-rk');W=R/'_build/continuation-resource-20261112';A=W/'acceptance';S=A/'snapshot';B=A/'fresh-build';P=A/'pristine';PB=A/'pristine-build'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
dump=lambda p,x:p.write_text(json.dumps(x,indent=2)+'\n')
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
base=read(W/'baseline/proofs.json');candidate=read(A/'candidate.json')
def verify():
 assert all(sha(R/f)==h for f,h in base.items()),'prior proof drift'
 assert all(sha(R/f)==h for f,h in candidate['sources'].items()),'candidate drift'
 assert sha(R/'theories/self_consistency/dune')==candidate['dune_sha256'],'registration drift'
 assert all(sha(S/f)==h for f,h in read(A/'snapshot-hashes.json').items()),'snapshot drift'
 assert all(sha(P/f)==h for f,h in read(A/'pristine-hashes.json').items()),'pristine drift'
 g=read(W/'baseline/git.json')
 assert sha(R/'.git/index')==g['index'],'index drift'
 assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R).decode().strip()==g['head']
 assert hashlib.sha256(subprocess.check_output(['git','diff','--cached','--binary'],cwd=R)).hexdigest()==g['staged']
 for f,h in read(W/'baseline/files.json').items():
  if f in ['AGENTS.md','dune-project','tools/check-rocq-dev.sh','theories/CombinatoryLogic-rk/build-note.sh']:assert sha(R/f)==h,('protected input drift',f)
verify();stage=sys.argv[1]
env=os.environ.copy();tc=Path('/Users/akuklev/.local/share/pts-rk-ci');env.update(PATH=str(tc/'bin')+':'+env['PATH'],OPAMROOT=str(tc/'opam'),OPAMSWITCH='pts-rk-ci')
paths=[]
for parent,lib in [('theories','PTSrk'),('theories/Interpretation_of_R','Interpretation_of_R'),('theories/NormalizationComplexity','PTSrk.NormalizationComplexity'),('theories/self_consistency','PTSrk.SelfConsistency'),('theories/continuation_audit','PTSrk.ContinuationVerification')]:paths+=['-Q',str(B/'default'/parent),lib]
commands={
 'fresh':['bash',str(S/'tools/check-rocq-dev.sh'),'theories/continuation_audit/ContinuationAudit.vo'],
 'kernel':['opam','exec','--','timeout','300','rocq','check','-o','-bytecode-compiler','yes',*paths,'PTSrk.ContinuationVerification.ContinuationAudit'],
 'pristine-build':['opam','exec','--','timeout','120','dune','build','--root',str(P),'--build-dir',str(PB),'--display=short','--no-buffer','-j','2','theories/Ranks.vo'],
 'pristine-kernel':['opam','exec','--','timeout','120','rocq','check','-o','-bytecode-compiler','yes','-Q',str(PB/'default/theories'),'PTSrk','PTSrk.Ranks']}
assert stage in commands
if stage=='fresh':
 assert not B.exists();env.update(PTSRK_DEV_BUILD_DIR=str(B),PTSRK_DEV_LOG_DIR=str(A/'driver-logs'),DIRECT_R_STAGE_SECONDS='300',DIRECT_R_JOBS='2')
if stage=='pristine-build':assert not PB.exists()
if stage in ['kernel','pristine-kernel']:
 prev='fresh'if stage=='kernel'else'pristine-build';assert read(A/(prev+'.result.json'))['exit']==0
 assert (A/(prev+'.tool-completion.json')).exists(),'retrieve prior tool completion first'
objects={str(p.relative_to(B)):sha(p)for p in B.rglob('*.vo')}if stage=='kernel'else{}
cmd=commands[stage];meta={'stage':stage,'argv':cmd,'cwd':str(R),'start':now(),'toolchain_env':{k:env[k]for k in ['PATH','OPAMROOT','OPAMSWITCH']},'driver_env':{k:env[k]for k in ['PTSRK_DEV_BUILD_DIR','PTSRK_DEV_LOG_DIR','DIRECT_R_STAGE_SECONDS','DIRECT_R_JOBS']if k in env}}
assert not(A/(stage+'.result.json')).exists();dump(A/(stage+'.command.json'),meta);tick=time.monotonic()
with(A/(stage+'.log')).open('x')as log:r=subprocess.run(cmd,cwd=R,env=env,stdout=log,stderr=subprocess.STDOUT)
result={'stage':stage,'exit':r.returncode,'seconds':time.monotonic()-tick,'completion':now()}
try:
 verify()
 if stage=='kernel':assert objects=={str(p.relative_to(B)):sha(p)for p in B.rglob('*.vo')}
 result['preservation']='pass'
except Exception as error:result['preservation']='fail';result['error']=repr(error)
dump(A/(stage+'.result.json'),result);print(json.dumps(result))
if r.returncode:print('\n'.join(l for l in(A/(stage+'.log')).read_text().splitlines()if len(l)<600)[-2800:])
sys.exit(r.returncode or (0 if result['preservation']=='pass'else 1))
