from pathlib import Path
from shutil import copyfile
import sys,re,hashlib,json,os
root=Path.cwd()
dest=root/'_build/consistency-fused-20261119'/os.environ.get('PARTIAL_WORKER_SNAPSHOT','workspace')
libs={'PTSrk':'theories','PTSrk.SelfConsistency':'theories/self_consistency','PTSrk.NormalizationComplexity':'theories/NormalizationComplexity','Interpretation_of_R':'theories/Interpretation_of_R'}
deps={k:set() for k in libs}
pending=[('PTSrk.SelfConsistency',m) for m in sys.argv[1:]]
seen={}
while pending:
 lib,mod=pending.pop()
 path=Path(libs[lib])/(mod+'.v')
 if str(path) in seen: continue
 code=(root/path).read_bytes()
 seen[str(path)]=hashlib.sha256(code).hexdigest()
 (dest/path).parent.mkdir(parents=True,exist_ok=True)
 (dest/path).write_bytes(code)
 clean=re.sub(r'\(\*.*?\*\)',' ',code.decode(),flags=re.S)
 for m in re.finditer(r'(?:(?:From)\s+([\w.]+)\s+)?Require\s+(?:(?:Import|Export)\s+)?([^;]+?)\.(?=\s|$)',clean):
  name=m[1]; tokens=re.sub(r'-?\([^)]*\)','',m[2]).split()
  for tok in tokens:
   if not re.fullmatch(r'[\w.]+',tok):continue
   q,t=(tok.rsplit('.',1) if '.' in tok else (name or lib,tok))
   if q not in libs:continue
   if not (root/libs[q]/(t+'.v')).exists(): continue
   pending.append((q,t))
   if q!=lib:deps[lib].add(q)
for lib,dirname in libs.items():
 files=sorted(Path(s).stem for s in seen if str(Path(s).parent)==dirname)
 if not files:continue
 (dest/dirname/'dune').write_text('(rocq.theory (name '+lib+') (package pts-rk) (modules '+' '.join(files)+') (theories Stdlib Equations '+('Ltac2 ' if 'ArithmeticTypedSourceReadbackHeight' in files else '')+' '.join(sorted(deps[lib]))+'))\n')
for name in ['dune-project','tools/check-rocq-dev.sh']:
 (dest/name).parent.mkdir(parents=True,exist_ok=True)
 copyfile(root/name,dest/name)
(dest.parent/'source-map.json').write_text(json.dumps(seen,sort_keys=True,indent=2)+'\n')
print(len(seen),'sources')
