from pathlib import Path
import datetime,hashlib,json,os,re,shutil,subprocess,sys,time
R=Path('/Users/akuklev/air/pts-rk');W=R/'_build/consistency-transport-depth-20261115';A=W/'acceptance';S=A/'snapshot';B=A/'fresh-build';P=A/'pristine';PB=A/'pristine-build'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
dump=lambda p,x:p.write_text(json.dumps(x,indent=2)+'\n')
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
mods=read(W/'modules.json');base=read(W/'baseline/proofs.json')
libs=[('theories','PTSrk','Stdlib Equations'),('theories/Interpretation_of_R','Interpretation_of_R','Stdlib Equations PTSrk'),('theories/NormalizationComplexity','PTSrk.NormalizationComplexity','Stdlib Equations PTSrk'),('theories/self_consistency','PTSrk.SelfConsistency','Stdlib Equations PTSrk Interpretation_of_R PTSrk.NormalizationComplexity'),('theories/transport_depth_audit','PTSrk.TransportDepthVerification','Stdlib Equations PTSrk PTSrk.SelfConsistency')]
env=os.environ.copy();tc=Path('/Users/akuklev/.local/share/pts-rk-ci');env.update(PATH=str(tc/'bin')+':'+env['PATH'],OPAMROOT=str(tc/'opam'),OPAMSWITCH='pts-rk-ci')
def preserve():
 assert all(sha(R/f)==h for f,h in base.items()),'prior proof changed'
 g=read(W/'baseline/git.json')
 assert sha(R/'.git/index')==g['index'],'index changed'
 assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R).decode().strip()==g['head']
 assert hashlib.sha256(subprocess.check_output(['git','diff','--cached','--binary'],cwd=R)).hexdigest()==g['staged']
 if (A/'candidate.json').exists():
  c=read(A/'candidate.json');assert all(sha(R/f)==h for f,h in c['sources'].items())
  assert sha(R/'theories/self_consistency/dune')==c['dune_sha256']
  assert all(sha(S/f)==h for f,h in read(A/'snapshot-hashes.json').items())
  assert all(sha(P/f)==h for f,h in read(A/'pristine-hashes.json').items())
preserve();stage=sys.argv[1]
if stage=='prepare':
 A.mkdir(exist_ok=False);S.mkdir();refs={};selected={};decls=[]
 for m in mods:
  f='theories/self_consistency/'+m+'.v';matches=[]
  for d in sorted((W/'checks').iterdir()):
   if not(d/'result.json').exists():continue
   v=read(d/'result.json')
   if v['module']==m and v['exit']==0 and v['source_sha256']==sha(R/f):matches.append(d)
  assert matches,('missing passing check',m)
  d=matches[-1];assert read(d/'tool-completion.json')['exit_code']==0
  selected[m]=d.name;refs.update(read(d/'closure.json'))
  text=(R/f).read_text();stripped=re.sub(r'\(\*.*?\*\)','',text,flags=re.S)
  assert not re.search(r'\b(Admitted|admit|Axiom|Axioms|Parameter|Parameters)\b|Unset\s+(Guard|Universe)|bypass_check',stripped)
  assert all(line.rstrip()==line for line in text.splitlines())
  names=re.findall(r'^(?:Theorem|Lemma|Corollary|Definition|Fixpoint|Inductive|Record|Scheme|Combined Scheme|with)\s+(\w+)',text,re.M)+re.findall(r'^\|\s+(\w+)',text,re.M)
  decls.extend(m+'.'+m+'.'+n for n in dict.fromkeys(names))
 assert all(sha(R/f)==h for f,h in refs.items())
 for f in refs:
  d=S/f;d.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(R/f,d)
 for f in ['dune-project','tools/check-rocq-dev.sh']:
  d=S/f;d.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(R/f,d)
 for parent,lib,deps in libs[:-1]:
  names=sorted(Path(f).stem for f in refs if str(Path(f).parent)==parent)
  if not names:continue
  if not(S/'theories/Interpretation_of_R').exists():deps=deps.replace(' Interpretation_of_R','')
  (S/parent/'dune').write_text('(rocq.theory (name '+lib+') (package pts-rk) (modules '+' '.join(names)+') (theories '+deps+'))\n')
 Q=S/'theories/transport_depth_audit';Q.mkdir()
 (Q/'TransportDepthAudit.v').write_text('From PTSrk.SelfConsistency Require Import '+' '.join(mods)+'.\n'+''.join('Print Assumptions '+n+'.\n' for n in decls))
 (Q/'dune').write_text('(rocq.theory (name PTSrk.TransportDepthVerification) (package pts-rk) (modules TransportDepthAudit) (theories Stdlib Equations PTSrk PTSrk.SelfConsistency))\n')
 assert not list(S.rglob('*.vo'))
 dump(A/'source-map.json',refs);dump(A/'declarations.json',decls);dump(A/'selected-feedback.json',selected)
 dump(A/'snapshot-hashes.json',{str(p.relative_to(S)):sha(p) for p in S.rglob('*') if p.is_file()})
 old=R/'_build/consistency-obligations-20261113/arithmetic-acceptance';rev='723cf2ec61c737ae82ba33d2e7db44f650122b0e'
 for f,h in read(old/'pristine-hashes.json').items():
  original=old/'pristine'/f;assert sha(original)==h
  dest=P/f;dest.parent.mkdir(parents=True,exist_ok=True)
  if f.endswith('.v'):
   b=subprocess.check_output(['git','show',rev+':'+f],cwd=R);assert hashlib.sha256(b).hexdigest()==h;dest.write_bytes(b)
  else:shutil.copyfile(original,dest)
 dump(A/'pristine-hashes.json',{str(p.relative_to(P)):sha(p) for p in P.rglob('*') if p.is_file()})
 dump(A/'candidate.json',{'modules':mods,'sources':{f'theories/self_consistency/{m}.v':sha(R/'theories/self_consistency'/f'{m}.v') for m in mods},'dune_sha256':sha(R/'theories/self_consistency/dune'),'pristine_revision':rev,'declarations':len(decls),'snapshot_sources':len(refs)})
 versions={}
 for name,cmd in [('rocq',['rocq','--version']),('ocaml',['ocamlc','-version']),('dune',['dune','--version']),('equations',['opam','list','--installed','--short','--columns=name,version','rocq-equations'])]:
  argv=cmd if cmd[0]=='opam' else ['opam','exec','--',*cmd];r=subprocess.run(argv,cwd=R,env=env,capture_output=True,text=True);assert r.returncode==0
  versions[name]={'argv':argv,'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr}
 dump(A/'versions.json',versions);print(json.dumps({'sources':len(refs),'explicit_declarations':len(decls),'source_objects':0}));sys.exit(0)
if stage=='finalize':
 preserve();c=read(A/'candidate.json');stages={s:read(A/(s+'.result.json')) for s in ['fresh','kernel','pristine-build','pristine-kernel']}
 for s,r in stages.items():
  assert r['exit']==0 and r['preservation']=='pass'
  receipt=read(A/(s+'.tool-completion.json'));assert receipt['exit_code']==0 and json.loads(receipt['output'])==r
 summary=lambda p:'\n'.join(l.strip() for l in p.read_text().split('CONTEXT SUMMARY\n',1)[1].splitlines() if l.strip())
 ctx=summary(A/'kernel.log');assert ctx==summary(A/'pristine-kernel.log')
 assert '* Theory: Set is predicative' in ctx
 for line in ctx.splitlines():
  if any(x in line for x in ['type-in-type:','unsafe (co)fixpoints:','positivity is assumed:']):assert line.endswith('<none>')
 assert 'Modules were successfully checked' in (A/'kernel.log').read_text()
 log=(A/'fresh.log').read_text();reports=log.count('Closed under the global context');assert reports>=c['declarations'] and 'Axioms:' not in log
 objects={};compiled={}
 for p in (B/'default').rglob('*.vo'):
  rel=p.relative_to(B/'default');objects[str(rel)]=sha(p);source=str(rel.with_suffix('.v'));assert (S/source).is_file()
  if source.startswith('theories/transport_depth_audit/'):continue
  assert sha(S/source)==sha(R/source);compiled[source]=sha(R/source)
 assert compiled==read(A/'source-map.json');assert len(objects)==len(compiled)+1
 registration=(R/'theories/self_consistency/dune').read_text()
 for m in mods:
  line='   '+m+'\n';assert registration.count(line)==1;registration=registration.replace(line,'',1)
 alias='\n(alias\n (name certificate-transport-depth-audit)\n (deps '+ ' '.join(m+'.vo' for m in mods)+'))\n\n(alias\n (name audit)\n (deps (alias certificate-transport-depth-audit)))\n'
 assert registration.endswith(alias);registration=registration[:-len(alias)]
 assert registration==(W/'baseline/files/theories/self_consistency/dune').read_text()
 actual={str(p.relative_to(R)) for p in (R/'theories').rglob('*') if p.suffix in ['.v','.agda','.mm0','.mm1']}
 assert actual==set(base)|set(c['sources'])
 old=read(W/'baseline/files.json');protected=['AGENTS.md','dune-project','tools/check-rocq-dev.sh','theories/CombinatoryLogic-rk/CombinatoryPTS-rk.tex','theories/CombinatoryLogic-rk/CombinatoryPTS-rk.pdf'];assert all(sha(R/f)==old[f] for f in protected)
 final={'accepted':True,'scope':'source-only dependency closure; not full repository CI','completion':now(),'new_modules':mods,'prior_proofs_preserved':len(base),'current_proofs':len(actual),'explicit_declarations':c['declarations'],'total_closed_reports':reports,'canonical_sources':len(compiled),'objects':len(objects),'pristine_revision':c['pristine_revision'],'context_summary':ctx,'stages':stages,'git_preserved':read(W/'baseline/git.json'),'all_stage_completions_retrieved':True,'dune_exact_insertion':True,'note_unchanged':True,'stage_2':'open: initialization and one dependent beta step bounded; repeated transport and EA deductions absent'}
 dump(A/'compiled-sources.json',compiled);dump(A/'compiled-objects.json',objects);dump(A/'final.json',final);print(json.dumps({k:final[k] for k in ['accepted','scope','explicit_declarations','total_closed_reports','canonical_sources','objects','stage_2']}));sys.exit(0)
paths=sum((['-Q',str(B/'default'/d),l] for d,l,_ in libs if(S/d).exists()),[])
commands={
 'fresh':['bash',str(S/'tools/check-rocq-dev.sh'),'theories/transport_depth_audit/TransportDepthAudit.vo'],
 'kernel':['opam','exec','--','timeout','600','rocq','check','-o','-bytecode-compiler','yes',*paths,'PTSrk.TransportDepthVerification.TransportDepthAudit'],
 'pristine-build':['opam','exec','--','timeout','120','dune','build','--root',str(P),'--build-dir',str(PB),'--display=short','--no-buffer','-j','2','theories/Ranks.vo'],
 'pristine-kernel':['opam','exec','--','timeout','120','rocq','check','-o','-bytecode-compiler','yes','-Q',str(PB/'default/theories'),'PTSrk','PTSrk.Ranks']}
assert stage in commands
if stage=='fresh':
 assert not B.exists();env.update(PTSRK_DEV_BUILD_DIR=str(B),PTSRK_DEV_LOG_DIR=str(A/'driver-logs'),DIRECT_R_STAGE_SECONDS='600',DIRECT_R_JOBS='2')
if stage=='pristine-build':assert not PB.exists()
if stage in ['kernel','pristine-kernel']:
 prev='fresh' if stage=='kernel' else 'pristine-build';assert read(A/(prev+'.result.json'))['exit']==0;assert (A/(prev+'.tool-completion.json')).exists()
objects={str(p.relative_to(B)):sha(p) for p in B.rglob('*.vo')} if stage=='kernel' else {}
cmd=commands[stage];meta={'argv':cmd,'cwd':str(R),'start':now(),'runner_sha256':sha(Path(__file__)),'env':{k:env[k]for k in ['PATH','OPAMROOT','OPAMSWITCH','PTSRK_DEV_BUILD_DIR','PTSRK_DEV_LOG_DIR','DIRECT_R_STAGE_SECONDS','DIRECT_R_JOBS'] if k in env}}
assert not(A/(stage+'.result.json')).exists();dump(A/(stage+'.command.json'),meta);tick=time.monotonic()
with (A/(stage+'.log')).open('x') as log:r=subprocess.run(cmd,cwd=R,env=env,stdout=log,stderr=subprocess.STDOUT)
result={'stage':stage,'exit':r.returncode,'seconds':time.monotonic()-tick,'completion':now()}
try:
 preserve()
 if stage=='kernel':assert objects=={str(p.relative_to(B)):sha(p) for p in B.rglob('*.vo')}
 result['preservation']='pass'
except Exception as error:result['preservation']='fail';result['error']=repr(error)
dump(A/(stage+'.result.json'),result);print(json.dumps(result))
if r.returncode:print((A/(stage+'.log')).read_text()[-3000:])
sys.exit(r.returncode or (0 if result['preservation']=='pass'else 1))
