from pathlib import Path
import json, hashlib, tarfile, gzip, subprocess, re
from datetime import datetime, timezone

staging = Path('_build/consistency-fused-20261119')
archive = Path('docs/direct-r-handoff/verification/combinatory-goal5-fused-soundness-2026-11-19')
out = archive/'milestone63'
read = lambda p: json.loads(p.read_text())
hash_file = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
write = lambda p, x: p.write_text(json.dumps(x, indent=2, sort_keys=True)+'\n')
utc = lambda: datetime.now(timezone.utc).isoformat()
sources, roots, declarations = {}, set(), set()
counts = {}
old = read(archive/'milestone59/source-map.json')
for i in (60, 61, 62, 63):
    d = archive/f'milestone{i}'
    result = read(d/'results.json')
    source_map = read(d/'source-map.json')
    local_roots = set(read(d/'roots.json'))
    local_reports = set(read(d/'audit-declarations.json'))
    assert result == dict(canonical_sources=len(source_map), objects=len(source_map)+1,
        modules=len(local_roots), closed=len(local_reports), recursive_context_identical=True)
    for path, sha in source_map.items():
        assert sources.get(path, sha)==sha and hash_file(Path(path))==sha, path
    sources.update(source_map)
    roots.update(local_roots)
    declarations.update(local_reports)
    for stage in ('build','kernel'):
        rec=read(d/f'milestone{i}-{stage}.json')
        assert rec['exit']==0
        with gzip.open(d/f'milestone{i}-{stage}.log.gz','rb') as raw:
            assert hashlib.sha256(raw.read()).hexdigest()==rec['log_sha256']
    counts[i]=result
    if i==62:
        primary=dict(sources)
assert set(old)<=sources.keys()
edited={p:h for p,h in primary.items() if old.get(p)!=h}
repair='theories/self_consistency/ArithmeticFusedFutureFirstBinder.v'
edited[repair]=sources[repair]
assert len(edited)==16 and len(set(primary)-set(old))==12
for p in edited:
    data=Path(p).read_text()
    assert data.endswith('\n') and all(line==line.rstrip() for line in data.splitlines()),p
    assert not re.search(r'\b(?:Admitted|admit|Axioms?|Conjecture|Abort|unsafe_cast)\b|Unset\s+(?:Guard|Universe|Positivity)\s+Checking',data),p
normal = ['run.MtEhUu','run.tuQqgp','run.wj6kWh','run.wpFN3B','run.LBXFWj','run.8RWje7','run.oBDPTI','run.43Fz1C']
feedback, attempts = {}, []
for src,sha in sorted(edited.items()):
    name=Path(src).stem
    latest=None
    for p in sorted((staging/'feedback').glob(name+'-base37-*/receipt.json')):
        rec=read(p)
        if rec['start']<'2026-11-21T02:14:00':
            continue
        attempts.append(p)
        if rec['sha256']==sha and not rec['exit'] and (latest is None or rec['end']>latest[1]['end']):
            latest=(p,rec)
    assert latest, name
    p,rec=latest
    feedback[name]={'local_receipt':str(p),'source_sha256':sha,'end':rec['end'],'seconds':rec['seconds'],'exit':rec['exit']}
original=['ArithmeticFusedCapturedBinderReplay','ArithmeticFusedCapturedPaths','ArithmeticFusedPhysicalVariable','ArithmeticIndexOffsetExchange']
manifest=Path('theories/self_consistency/dune').read_text()
module_list=manifest.split('(name fused-consistency-audit)')[1].split('(alias')[0]
assert all(re.search(r'^   '+name+r'\.vo\s*$',module_list,re.M) for name in original)
bundle=out/'incremental-logs.tar.gz'
runs={}
with tarfile.open(bundle,'w:gz') as tar:
    for p in attempts:
        for n in ('receipt.json','check.log'):
            tar.add(p.with_name(n),arcname=str(Path('focused')/p.parent.name/n))
    for run in normal:
        d=Path('_build/rocq-dev-logs')/run
        for n in ('command.txt','start.txt','end.txt','elapsed-seconds.txt','exit.txt','build.log'):
            tar.add(d/n,arcname=str(Path('canonical')/run/n))
        rc=int((d/'exit.txt').read_text())
        assert rc==(1 if run in ('run.wpFN3B','run.8RWje7') else 0),(run,rc)
        runs[run]={'exit':rc,'seconds':int((d/'elapsed-seconds.txt').read_text()),'log_sha256':hash_file(d/'build.log')}
live={'checked_at':utc(),'head':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
      'runs':counts,'distinct_sources':len(sources),'distinct_roots':len(roots),'distinct_named_reports':len(declarations),
      'every_live_source_matches':True,'every_overlapping_source_agrees':True,'locally_edited_since_59':edited,
      'new_development_sources_since_59':sorted(set(primary)-set(old)),'newly_audited_existing_sources_in_63':len(set(sources)-set(primary)),
      'preexisting_caller_sha256_before_repair':'400365255810d304962fd0640c20ba6937582759293d5443902a2617b24fdd47','pristine_commit':'723cf2ec61c737ae82ba33d2e7db44f650122b0e',
      'canonical_manifest_sha256':hash_file(Path('theories/self_consistency/dune')),
      'incremental_logs':bundle.name,'incremental_logs_sha256':hash_file(bundle),'canonical_runs':runs,
      'focused_final_versions':feedback,'focused_attempts':len(attempts),
      'failed_focused_attempts':sum(bool(read(p)['exit']) for p in attempts),
      'focused_timeouts':sum(read(p)['exit']==124 for p in attempts),
      'driver_hashes':{n:hash_file(staging/n) for n in ('baseline.json','snapshot.py','prepare.py','run-milestone.py','run-stage.py','check-milestone.py','feedback37.py')}}
write(out/'live-check.json',live)
print('Verified',len(sources),'distinct live sources,',len(roots),'roots,',len(declarations),'declarations,',len(edited),'edited proofs.')
print('Canonical',[(k,v['exit'],v['seconds']) for k,v in runs.items()])
