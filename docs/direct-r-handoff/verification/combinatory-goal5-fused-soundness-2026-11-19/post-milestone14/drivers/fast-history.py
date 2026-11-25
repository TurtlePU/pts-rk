from pathlib import Path
import subprocess,sys,re,hashlib,datetime,json,time,os
b=Path('_build/consistency-fused-20261119').resolve()
wrk=Path('/private/tmp/pts-worker-calls.fiqcZT/graded-final')
d=b/'fast-history';d.mkdir(exist_ok=True)
for p in wrk.glob('*.vo'):
 if not (d/p.name).exists():(d/p.name).symlink_to(p)
base=b/'acceptance/milestone10-build/default/theories'
lib=Path('theories/self_consistency')
rx=re.compile(r'From\s+PTSrk.SelfConsistency\s+Require\s+(?:Import\s+|Export\s+)?([\w\s]+)\.')
def compile(n,force=False):
 vo=d/(n+'.vo')
 if not force and vo.exists():return
 src=lib/(n+'.v')
 if not src.exists():src=b/'proofs'/(n+'.v')
 if not src.exists():return
 dat=src.read_bytes(); own=hashlib.sha256(dat).hexdigest()
 for m in rx.finditer(re.sub(r'\(\*.*?\*\)',' ',dat.decode(),flags=re.S)):
  for dep in m[1].split():compile(dep)
 (d/(n+'.v')).write_bytes(dat)
 rec=b/'feedback'/(n+'-history-'+own[:12]);rec.mkdir(exist_ok=True)
 cmd=[str(Path.home()/'.local/share/pts-rk-ci/opam/pts-rk-ci/bin/rocq'),'c','-time','-q','-Q',str(base),'PTSrk','-Q',str(base/'Interpretation_of_R'),'Interpretation_of_R','-Q',str(base/'NormalizationComplexity'),'PTSrk.NormalizationComplexity','-Q',str(d),'PTSrk.SelfConsistency',str(d/(n+'.v'))]
 start=datetime.datetime.now(datetime.timezone.utc).isoformat();tt=time.monotonic()
 with (rec/'check.log').open('w') as f: r=subprocess.run(cmd,cwd=d,stdout=f,stderr=subprocess.STDOUT)
 (rec/'receipt.json').write_text(json.dumps(dict(cmd=cmd,source=str(src),start=start,end=datetime.datetime.now(datetime.timezone.utc).isoformat(),seconds=time.monotonic()-tt,sha256=own,exit=r.returncode),indent=2)+'\n')
 print(n,r.returncode,flush=True)
 if r.returncode: print((rec/'check.log').read_text()[-1300:]);sys.exit(r.returncode)
for name in sys.argv[1:]:compile(name,True)
