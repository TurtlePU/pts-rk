from pathlib import Path
import datetime,hashlib,json,re,shutil,subprocess
R=Path('/Users/akuklev/air/pts-rk');W=R/'_build/tower-resource-reuse-20261112';A=W/'acceptance'
G=R/'docs/direct-r-handoff/verification/combinatory-goal5-tower-resource-reuse-2026-11-12'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
dump=lambda p,x:p.write_text(json.dumps(x,indent=2)+'\n')
base=read(W/'baseline/proofs.json');cand=read(A/'candidate.json');mods=cand['modules']
assert all(sha(R/f)==h for f,h in base.items())
assert all(sha(R/f)==h for f,h in cand['sources'].items())
actual={str(p.relative_to(R))for p in(R/'theories').rglob('*')if p.suffix in ['.v','.agda','.mm0','.mm1']}
assert actual==set(base)|set(cand['sources'])
git=read(W/'baseline/git.json');assert sha(R/'.git/index')==git['index']
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R).decode().strip()==git['head']
assert hashlib.sha256(subprocess.check_output(['git','diff','--cached','--binary'],cwd=R)).hexdigest()==git['staged']
oldfiles=read(W/'baseline/files.json')
for f,h in oldfiles.items():
 if f.endswith(('.tex','.pdf'))or f in ['dune-project','tools/check-rocq-dev.sh','AGENTS.md']:assert sha(R/f)==h
assert all(sha(A/'snapshot'/f)==h for f,h in read(A/'snapshot-hashes.json').items())
for f,h in read(A/'pristine-hashes.json').items():
 assert sha(A/'pristine'/f)==h
 assert hashlib.sha256(subprocess.check_output(['git','show',cand['pristine_revision']+':'+f],cwd=R)).hexdigest()==h
stages={s:read(A/(s+'.result.json'))for s in ['fresh','kernel','pristine-build','pristine-kernel']}
for s,r in stages.items():
 assert r['exit']==0 and r['preservation']=='pass'
 t=read(A/(s+'.tool-completion.json'));assert t['exit_code']==0
 assert json.loads(t['output'])==r
summary=lambda p:'\n'.join(l.strip()for l in p.read_text().split('CONTEXT SUMMARY\n',1)[1].splitlines()if l.strip())
ctx=summary(A/'kernel.log');assert ctx==summary(A/'pristine-kernel.log')
assert '* Theory: Set is predicative' in ctx
for line in ctx.splitlines():
 if any(x in line for x in ['type-in-type:','unsafe (co)fixpoints:','positivity is assumed:']):assert line.endswith('<none>')
assert 'Modules were successfully checked' in(A/'kernel.log').read_text()
log=(A/'fresh.log').read_text();reports=log.count('Closed under the global context')
decls=read(A/'declarations.json');assert len(decls)==170
assert reports>=len(decls) and 'Axioms:'not in log
compiled={};objects={}
for p in(A/'fresh-build/default').rglob('*.vo'):
 rel=p.relative_to(A/'fresh-build/default');objects[str(rel)]=sha(p)
 source=str(rel.with_suffix('.v'));q=A/'snapshot'/source;assert q.is_file()
 if source.startswith('theories/tower_reuse_audit/'):continue
 assert sha(q)==sha(R/source);compiled[source]=sha(q)
assert set(cand['sources'])<=set(compiled)
assert len(objects)==len(compiled)+1
registration=(R/'theories/self_consistency/dune').read_text();s=registration
for m in mods:
 line='   '+m+'\n';assert s.count(line)==1;s=s.replace(line,'',1)
block=read(W/'registration.json')['block'];assert s.endswith(block);s=s[:-len(block)]
assert hashlib.sha256(s.encode()).hexdigest()==oldfiles['theories/self_consistency/dune']
final={'status':'pass','scope':'fresh resource-reuse dependency closure, not full repository CI',
 'roadmap_status':'resource-interface gate complete; broad native-domain/soundness stage open',
 'new_modules':mods,'prior_proofs_preserved':len(base),'current_proofs':len(actual),
 'explicit_declarations':len(decls),'total_closed_reports':reports,
 'compiled_canonical_sources':len(compiled),'compiled_objects':len(objects),
 'pristine_revision':cand['pristine_revision'],'context_summary':ctx,'stages':stages,
 'git_preserved':git,'dune_exact_insertion':True,'note_tex_pdf_unchanged':True,
 'retrieved_all_stage_completions':True,'active_gate_checkers':False}
dump(A/'compiled-sources.json',compiled);dump(A/'compiled-objects.json',objects);dump(A/'final.json',final)
E=G/'acceptance';E.mkdir(exist_ok=False)
for p in A.iterdir():
 if p.is_file():shutil.copyfile(p,E/p.name)
support=G/'support';support.mkdir()
for f in ['check.py','prepare-acceptance.py','run-acceptance.py','finalize.py','modules.json','registration.json','setup.json','versions.json']:
 shutil.copyfile(W/f,support/f)
shutil.copyfile(R/'tools/check-rocq-dev.sh',support/'check-rocq-dev.sh')
(support/'dune.source.txt').write_text(registration)
shutil.copyfile(A/'snapshot/theories/tower_reuse_audit/TowerReuseAudit.v',support/'TowerReuseAudit.v')
baseline_map={}
for p in(W/'baseline').rglob('*'):
 if not p.is_file():continue
 rel=p.relative_to(W/'baseline');dest=G/'baseline'/rel
 if dest.name in ['dune','dune-project','dune-workspace']:dest=dest.with_name(dest.name+'.source.txt')
 dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,dest)
 baseline_map[str(rel)]=str(dest.relative_to(G))
dump(G/'baseline-map.json',baseline_map)
pool=G/'source-versions';pool.mkdir();feedback=G/'feedback';feedback.mkdir();rows=[]
for d in sorted((W/'checks').iterdir()):
 dest=feedback/d.name;dest.mkdir();row={'label':d.name,'files':{}}
 for p in d.iterdir():
  if not p.is_file():continue
  if p.suffix=='.v':
   name=sha(p)+'.v'
   if not(pool/name).exists():shutil.copyfile(p,pool/name)
   row['files'][p.name]='source-versions/'+name
  else:
   shutil.copyfile(p,dest/p.name);row['files'][p.name]='feedback/'+d.name+'/'+p.name
 row['result']=read(d/'result.json');row['tool_completion_retained']=(d/'tool-completion.json').exists();rows.append(row)
dump(G/'feedback-index.json',rows)
finalsources={}
for f,h in cand['sources'].items():
 name=h+'.v'
 if not(pool/name).exists():shutil.copyfile(R/f,pool/name)
 finalsources[f]={'sha256':h,'snapshot':'source-versions/'+name}
dump(G/'source-map.json',finalsources)
print(json.dumps({k:final[k]for k in ['status','prior_proofs_preserved','current_proofs','explicit_declarations','total_closed_reports','compiled_canonical_sources','compiled_objects']}))
