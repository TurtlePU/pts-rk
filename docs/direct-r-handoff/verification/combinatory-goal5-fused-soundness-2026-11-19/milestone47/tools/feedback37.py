from pathlib import Path
import re,sys,os,hashlib,json,subprocess,time,datetime,fcntl
root=Path.cwd();b=root/'_build/consistency-fused-20261119';out=b/'latest-feedback37';out.mkdir(exist_ok=True);src=root/'theories/self_consistency'
base=b/'acceptance/milestone37-build/default/theories';lib=base/'self_consistency';rocq=Path.home()/'.local/share/pts-rk-ci/opam/pts-rk-ci/bin/rocq'
h=lambda v:hashlib.sha256(v).hexdigest()
basehash=json.loads((b/'acceptance/milestone37-metadata/source-map.json').read_bytes())
pattern=re.compile(r'From\s+PTSrk.SelfConsistency\s+Require\s+(?:Import\s+|Export\s+)?([\w\s]+)\.')
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
lock=(out/'.build.lock').open('w');fcntl.flock(lock,fcntl.LOCK_EX)
for item in lib.glob('*.vo'):
 target=out/item.name
 if not target.exists():target.symlink_to(item)
seen={}
def visit(n):
 if n in seen:return seen[n]
 canonical=src/(n+'.v');work=b/'proofs'/(n+'.v');slim=b/'slim'/(n+'.v')
 p=slim if slim.exists() and os.getenv('FUSED_SLIM') else canonical if canonical.is_file() else work
 overlay=Path(os.environ['FUSED_SOURCE_OVERLAY']).resolve()/(n+'.v') if os.environ.get('FUSED_SOURCE_OVERLAY') else None
 if overlay and overlay.is_file():p=overlay
 data=p.read_bytes();own=h(data);changed=basehash.get('theories/self_consistency/'+n+'.v')!=own or not (lib/(n+'.vo')).exists()
 deps=sorted({v for m in pattern.finditer(re.sub(r'\(\*.*?\*\)',' ',data.decode(),flags=re.S)) for v in m[1].split() if (src/(v+'.v')).exists() or (b/'proofs'/(v+'.v')).exists()})
 keys=[visit(d) for d in deps];key=h((own+' '+','.join(keys)).encode()) if changed or any(keys) else ''
 stamp=out/(n+'.stamp');vo=out/(n+'.vo')
 if not key and vo.exists() and not vo.is_symlink():
  # An already tested edited module may have reverted to its base version.
  key=h(('restore '+own).encode())
 if key and (not vo.exists() or not stamp.exists() or stamp.read_text()!=key):
  if vo.is_symlink():vo.unlink()
  path=out/(n+'.v');path.write_bytes(data);run=b/'feedback'/(n+'-base37-'+key[:12]);run.mkdir(exist_ok=True)
  cmd=[str(rocq),'c','-q','-time','-Q',str(base),'PTSrk','-Q',str(base/'Interpretation_of_R'),'Interpretation_of_R','-Q',str(base/'NormalizationComplexity'),'PTSrk.NormalizationComplexity','-Q',str(out),'PTSrk.SelfConsistency',str(path)]
  rec={'start':now(),'cmd':cmd,'source':str(p.relative_to(root)),'sha256':own};t=time.monotonic()
  with (run/'check.log').open('w') as f:
   limit=float(os.environ['FUSED_PROOF_SECONDS']) if os.environ.get('FUSED_PROOF_SECONDS') and n in sys.argv[1:] else None
   try:r=subprocess.run(cmd,cwd=out,stdout=f,stderr=subprocess.STDOUT,timeout=limit)
   except subprocess.TimeoutExpired:r=subprocess.CompletedProcess(cmd,124);f.write('\nScoped feedback check reached its '+str(limit)+' second allowance.\n')
  rec.update(exit=r.returncode,seconds=round(time.monotonic()-t,3),end=now());(run/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
  print(n,r.returncode,rec['seconds'],flush=True)
  if r.returncode:
   L=(run/'check.log').read_text().splitlines();ix=next((i for i,x in enumerate(L) if x.startswith('Error')),len(L)-2)
   print('\n'.join(line[:210] for line in L[max(ix-1,0):ix+4]),' '.join(L[-2:])[-280:],flush=True);sys.exit(r.returncode)
  stamp.write_text(key)
 seen[n]=key;return key
for name in sys.argv[1:]:visit(name)
