import subprocess,sys,shutil,re
from pathlib import Path
w=Path(__file__).resolve().parent
root=Path('/Users/akuklev/air/pts-rk');tc=Path.home()/'.local/share/pts-rk-ci/opam/pts-rk-ci/bin/rocq'
q=[]
for d,l in [('theories','PTSrk'),('theories/Interpretation_of_R','Interpretation_of_R'),('theories/NormalizationComplexity','PTSrk.NormalizationComplexity'),('theories/self_consistency','PTSrk.SelfConsistency')]:
 if (w/d).exists():q+=['-Q',str(w/d),l]
dir=w/'theories/self_consistency'
src=dir/(sys.argv[1]+'.v')
missing={src.stem}
stack=[src.stem]
while stack:
 m=stack.pop(); t=dir/(m+'.v'); (None if t.exists() else shutil.copyfile(root/'theories/self_consistency'/t.name,t))
 for name in re.findall(r'[A-Za-z0-9_]+',t.read_text().split('Module ')[0]):
  if name not in missing and not (dir/(name+'.vo')).exists() and (root/'theories/self_consistency'/(name+'.v')).exists(): missing.add(name); stack.append(name)
while missing:
 progressed=[]
 for m in sorted(missing):
  t=dir/(m+'.v');ids=set(re.findall(r'[A-Za-z0-9_]+',t.read_text().split('Module ')[0]));deps=(ids&missing)-{m}
  if deps:continue
  p=subprocess.run([str(tc),'c',*q,str(t)],cwd=w,text=True,capture_output=True)
  print(m,p.returncode,flush=True)
  if p.returncode:print(p.stderr[:1400],p.stderr[-700:],flush=True);sys.exit(1)
  if m==src.stem:print(p.stdout.strip(),flush=True)
  progressed.append(m)
 if not progressed:raise ValueError(missing)
 missing-=set(progressed)
