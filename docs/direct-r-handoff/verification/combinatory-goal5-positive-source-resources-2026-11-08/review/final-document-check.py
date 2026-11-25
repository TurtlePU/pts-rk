from pathlib import Path
import datetime, hashlib, json, os, re, subprocess, urllib.parse

# Root executes only after final documents and the separate accepted final note archive exist.
os.environ['GIT_OPTIONAL_LOCKS'] = '0'

ROOT = Path('/Users/akuklev/air/pts-rk')
BASE = ROOT / 'docs/direct-r-handoff/verification/combinatory-goal5-positive-source-resources-2026-11-08'
NOTE_DIRECTORY = os.environ.get('NOTEDIR', 'note-final-v3')
assert re.fullmatch(r'note-final(?:-v[1-9][0-9]*)?', NOTE_DIRECTORY), 'Note archive must be a local gate version'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
documents = [
    'README.md',
    'docs/direct-r-handoff/STATE.md',
    'docs/direct-r-handoff/DECISIONS.md',
    'docs/direct-r-handoff/BUILD.md',
    'theories/self_consistency/README.md',
    'theories/self_consistency/README.tex',
    'theories/self_consistency/LOW-VALIDITY-PILOT.md',
    'theories/self_consistency/EVIDENCE.md',
    'theories/CombinatoryLogic-rk/README.md',
    'theories/CombinatoryLogic-rk/EVIDENCE.md',
    'theories/CombinatoryLogic-rk/CONSISTENCY-ROUTES.md',
    'theories/CombinatoryLogic-rk/GOALS45-AUDIT.md',
    *[str((BASE / name).relative_to(ROOT)) for name in
      ['SETUP.md', 'CONSTRUCTION.md', 'COMMANDS.md', 'GROWTH.md', 'NEXT.md',
       'review/worker-feedback-metadata-amendment.md']],
]
missing, count = [], 0
for rel in documents:
    p = ROOT / rel
    for raw in re.findall(r'\[[^\]]*\]\(([^)]+)\)', p.read_text()):
        url = urllib.parse.urlsplit(raw.strip().strip('<>'))
        if url.scheme or not url.path:
            continue
        count += 1
        if not (p.parent / urllib.parse.unquote(url.path)).exists():
            missing.append([rel, raw])

acceptance = BASE / 'acceptance'
manifest = read(acceptance / 'manifest.json')
for rel, h in manifest.items():
    assert sha(acceptance / rel) == h, ('acceptance artifact', rel)
references = read(acceptance / 'source-map.json')
for rel, row in references.items():
    assert sha(acceptance / row['archive']) == row['sha256'], ('canonical source', rel)
frozen = read(acceptance / 'frozen-sources.json')
for rel, h in frozen.items():
    assert sha(ROOT / rel) == h, ('live frozen source', rel)
final = read(acceptance / 'final.json')
assert final['accepted'] and final['all_public_closed'] and final['pristine_inventory_exact']
assert final['recursive_vm_kernel'] and final['registration']['exact_authorized_line_insertions']
assert (acceptance / 'inventory.txt').read_bytes() == (acceptance / 'pristine-inventory.txt').read_bytes()
assert sha(ROOT / 'theories/self_consistency/dune') == final['registration']['live_dune_sha256']
release = read(acceptance / 'release-final.json')
assert release['released'] and release['all2366_prior_proofs_unchanged']
assert release['no_unexpected_added_proofs']
assert release['generic_final_sha256'] == sha(acceptance / 'final.json')
prior = read(acceptance / 'baseline/proofs.json')
assert len(prior) == 2366
assert len(final['modules']) == len(set(final['modules'])) == 7
assert final['public_declarations'] == 83 and final['total_closed_reports'] == 194
assert final['compiled_sources'] == len(frozen) == 65 and final['compiled_objects'] == 66
candidates = ['theories/self_consistency/' + m + '.v' for m in final['modules']]
assert set(candidates).isdisjoint(prior)
current = {str(p.relative_to(ROOT)): sha(p) for p in (ROOT / 'theories').rglob('*')
           if p.is_file() and p.suffix in ('.v', '.agda', '.mm0', '.mm1')}
assert current == prior | {p: frozen[p] for p in candidates}
assert len(current) == 2373
# Preserve configuration/vendor/Git state as it exists now, in addition to
# verifying the archived successful release guard.
configs = read(acceptance / 'baseline/configs.json')
for rel, h in configs.items():
    expected = final['registration']['live_dune_sha256'] if rel == 'theories/self_consistency/dune' else h
    assert sha(ROOT / rel) == expected, ('current configuration', rel)
for rel, h in read(acceptance / 'baseline/vendor-zfc.json').items():
    assert sha(ROOT / rel) == h, ('current vendor source', rel)
for rel in ['dune', 'dune-workspace']:
    assert not (ROOT / rel).exists(), ('unexpected root Dune configuration', rel)
git_state = read(acceptance / 'baseline/baseline.json')['git']
assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip() == git_state['head']
index = Path(subprocess.check_output(['git', 'rev-parse', '--git-path', 'index'], cwd=ROOT, text=True).strip())
if not index.is_absolute():
    index = ROOT / index
assert sha(index) == git_state['index_sha256']
assert hashlib.sha256(subprocess.check_output(['git', 'diff', '--cached', '--binary'], cwd=ROOT)).hexdigest() == git_state['staged_sha256']

note = BASE / NOTE_DIRECTORY
audit = read(note / 'audit.json')
assert audit['accepted'] and audit['document_only'] and audit['visual_review']['passed']
# The stable comparison record owns actual changed-page data. Visual-review
# metadata need not duplicate those optional fields.
comparison = read(note / 'page-image-comparison.json')
assert comparison['all_current_pages_compared']
reviewed_pages = set(audit['visual_review']['pages_reviewed'])
assert set(comparison['actual_changed_pages']) <= reviewed_pages
inspection = audit['inspection']
assert inspection['status'] == 'pass' and inspection['all_pages_rendered']
assert set(inspection['required_visual_pages']) <= reviewed_pages
assert set(range(inspection['pages'] - inspection['appendix_pages'] + 1, inspection['pages'] + 1)) <= reviewed_pages
assert audit['link_audit']['local_targets_verified'] and not audit['link_audit']['missing_or_unexpected']
assert audit['verification']['all_pinned_unchanged'] and audit['verification']['protected_proofs'] == 2373
assert sha(ROOT / 'theories/CombinatoryLogic-rk/CombinatoryPTS-rk.tex') == audit['note_sha256']
assert sha(ROOT / 'theories/CombinatoryLogic-rk/CombinatoryPTS-rk.pdf') == audit['pdf_sha256']
nm = read(note / 'manifest.json')
for rel, h in nm['files'].items():
    assert sha(note / rel) == h, ('note artifact', rel)
for rel, row in nm['canonical_references'].items():
    assert sha(ROOT / row['origin']) == row['sha256'], ('note canonical', rel)

whitespace = [p for p in candidates if any(line.rstrip() != line
              for line in (ROOT / p).read_text().splitlines())]
new_document_whitespace = [p for p in documents if str(BASE.relative_to(ROOT)) in p
                          and any(line.rstrip() != line for line in (ROOT / p).read_text().splitlines())]
scoped = documents + candidates + ['theories/self_consistency/dune',
    'theories/CombinatoryLogic-rk/CombinatoryPTS-rk.tex',
    *['docs/direct-r-handoff/' + p for p in ['STATE.md', 'DECISIONS.md', 'BUILD.md']]]
r = subprocess.run(['git', 'diff', '--check', '--', *scoped], cwd=ROOT,
                   text=True, capture_output=True)
result = dict(
    at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    passed=not missing and not whitespace and not new_document_whitespace and r.returncode == 0,
    scope='Current local path links (not anchors or external reachability), accepted archive/source hashes, all prior proof preservation, note/PDF and scoped whitespace; no compiler invoked.',
    checker_sha256=sha(Path(__file__)),
    document_hashes={p: sha(ROOT / p) for p in documents},
    local_path_links_checked=count, missing_paths=missing,
    new_proof_whitespace_failures=whitespace,
    new_gate_document_whitespace_failures=new_document_whitespace,
    scoped_diff_exit=r.returncode, scoped_diff_output=r.stdout + r.stderr,
    acceptance_artifacts=len(manifest), canonical_source_references=len(references),
    live_frozen_sources=len(frozen), public_declarations=final['public_declarations'],
    prior_proofs_verified=len(prior), current_proofs_verified=len(current),
    note_artifacts=len(nm['files']), note_canonical_references=len(nm['canonical_references']),
    note_archive=NOTE_DIRECTORY, note_pages=inspection['pages'],
    note_proof_badges=inspection['rocq_badges'] + inspection['agda_badges'],
    note_local_targets=audit['link_audit']['local_links'],
    note_changed_pages=comparison['actual_changed_pages'],
    current_note_pdf_match=True, live_dune_matches_accepted_registration=True,
    current_configuration_vendor_HEAD_index_staged_preserved=True, git_optional_locks='0',
    root_visual_review='Root independently reviews the whole-source resource and growth discussion and the revised layout; actual changed pages and the complete MM0 appendix are verified against the accepted selected note audit.')
(BASE / 'review/final-document-check.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({k: v for k, v in result.items() if k != 'document_hashes'}, indent=2))
assert result['passed']
