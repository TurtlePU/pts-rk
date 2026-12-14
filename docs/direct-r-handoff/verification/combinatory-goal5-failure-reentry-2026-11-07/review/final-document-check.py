from pathlib import Path
import datetime,hashlib,json,re,subprocess,urllib.parse
ROOT=Path('/Users/akuklev/air/pts-rk')
BASE=ROOT/'docs/direct-r-handoff/verification/combinatory-goal5-failure-reentry-2026-11-07'
CONDITIONAL=ROOT/'docs/direct-r-handoff/verification/combinatory-goal5-conditional-observation-2026-11-07'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
documents=['README.md','theories/self_consistency/README.md',
 'theories/self_consistency/LOW-VALIDITY-PILOT.md','theories/self_consistency/EVIDENCE.md',
 'theories/CombinatoryLogic-rk/README.md','theories/CombinatoryLogic-rk/EVIDENCE.md',
 'theories/CombinatoryLogic-rk/GOALS45-AUDIT.md','theories/CombinatoryLogic-rk/CONSISTENCY-ROUTES.md',
 str((BASE/'FAILURE-PROTOCOL.md').relative_to(ROOT)),str((BASE/'COMMANDS.md').relative_to(ROOT)),
 str((BASE/'PRODUCER-DESIGN.md').relative_to(ROOT)),
 *[str((CONDITIONAL/name).relative_to(ROOT)) for name in ['COMMANDS.md','SETUP.md','SOURCE-REVIEW.md']]]
missing=[];count=0
for rel in documents:
 p=ROOT/rel
 for raw in re.findall(r'\[[^\]]*\]\(([^)]+)\)',p.read_text()):
  link=raw.strip().strip('<>');url=urllib.parse.urlsplit(link)
  if url.scheme or not url.path:continue
  target=urllib.parse.unquote(url.path)
  count+=1
  if not(p.parent/target).exists():missing.append([rel,raw])
proofs=[ROOT/'theories/self_consistency'/(m+'.v') for m in ['ResourceFailureState','ResourceSubstitutionFailureCoverage','ResourceFailureSelected','ResourceConditionalObservations']]
whitespace=[str(p.relative_to(ROOT)) for p in proofs if any(line.rstrip()!=line for line in p.read_text().splitlines())]
a=json.loads((BASE/'note-final/audit.json').read_text())
assert a['accepted']
assert sha(ROOT/'theories/CombinatoryLogic-rk/CombinatoryPTS-rk.tex')==a['note_sha256']
assert sha(ROOT/'theories/CombinatoryLogic-rk/CombinatoryPTS-rk.pdf')==a['pdf_sha256']
note_manifest=json.loads((BASE/'note-final/manifest.json').read_text())
for rel,h in note_manifest['files'].items():assert sha(BASE/'note-final'/rel)==h,('document artifact',rel)
for rel,row in note_manifest['canonical_references'].items():assert sha(ROOT/row['origin'])==row['sha256'],('document canonical',rel)
assert a['visual_review']['passed'] and a['visual_review']['all_changed_image_pages_visually_reviewed']
def verify_gate(base):
 acceptance=base/'acceptance'
 manifest=json.loads((acceptance/'manifest.json').read_text())
 for rel,h in manifest.items():assert sha(acceptance/rel)==h,('artifact',base.name,rel)
 references=json.loads((acceptance/'source-map.json').read_text())
 for rel,row in references.items():assert sha(acceptance/row['archive'])==row['sha256'],('canonical',base.name,rel)
 frozen=json.loads((acceptance/'frozen-sources.json').read_text())
 for rel,h in frozen.items():assert sha(ROOT/rel)==h,('live proof',base.name,rel)
 final=json.loads((acceptance/'final.json').read_text())
 assert final['accepted'] and final['pristine_inventory_exact'] and final['all_public_closed']
 assert final['registration']['exact_authorized_line_insertions']
 assert (acceptance/'inventory.txt').read_bytes()==(acceptance/'pristine-inventory.txt').read_bytes()
 return final,frozen,{'artifacts':len(manifest),'canonical_references':len(references),'live_frozen_sources':len(frozen),'public_declarations':final['public_declarations']}
main,main_frozen,main_counts=verify_gate(BASE)
conditional,conditional_frozen,conditional_counts=verify_gate(CONDITIONAL)
assert conditional['registration']['baseline_dune_sha256']==main['registration']['live_dune_sha256']
assert sha(ROOT/'theories/self_consistency/dune')==conditional['registration']['live_dune_sha256']
release=json.loads((CONDITIONAL/'acceptance/release-final.json').read_text())
assert release['released'] and release['all2329_prior_proofs_unchanged'] and release['no_unexpected_added_proofs']
assert release['generic_final_sha256']==sha(CONDITIONAL/'acceptance/final.json')
prior=json.loads((CONDITIONAL/'setup/baseline/proofs.json').read_text())
assert len(prior)==2329
for rel,h in prior.items():assert sha(ROOT/rel)==h,('prior proof',rel)
current={str(p.relative_to(ROOT)):sha(p) for p in (ROOT/'theories').rglob('*') if p.is_file() and p.suffix in ('.v','.agda','.mm0','.mm1')}
candidate='theories/self_consistency/ResourceConditionalObservations.v'
assert current==prior|{candidate:conditional_frozen[candidate]}
scoped=documents+['theories/self_consistency/dune','docs/direct-r-handoff/STATE.md','docs/direct-r-handoff/DECISIONS.md','docs/direct-r-handoff/BUILD.md','theories/CombinatoryLogic-rk/CombinatoryPTS-rk.tex']
r=subprocess.run(['git','diff','--check','--',*scoped],cwd=ROOT,text=True,capture_output=True)
result=dict(at=datetime.datetime.now(datetime.timezone.utc).isoformat(),passed=not missing and not whitespace and r.returncode==0,
 scope='Current-document local path links (anchors and external reachability not checked), current note/PDF audit hashes, new-proof whitespace and scoped diff; no compiler invoked.',
 document_hashes={rel:sha(ROOT/rel) for rel in documents},local_path_links_checked=count,missing_paths=missing,
 new_proof_whitespace_files=len(proofs),whitespace_failures=whitespace,scoped_git_diff_check_exit=r.returncode,scoped_git_diff_check_output=r.stdout+r.stderr,
 note_pdf_match_accepted_audit=True,note_artifacts_verified=len(note_manifest['files']),note_canonical_references_verified=len(note_manifest['canonical_references']),
 acceptance_gates={'failure_reentry':main_counts,'conditional_observation':conditional_counts},live_frozen_proofs_verified=len(main_frozen|conditional_frozen),
 prior_proofs_verified=len(prior),current_proofs_verified=len(current),live_dune_matches_sequential_accepted_registration=True)
(BASE/'review/final-document-check.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='document_hashes'},indent=2))
assert result['passed']
