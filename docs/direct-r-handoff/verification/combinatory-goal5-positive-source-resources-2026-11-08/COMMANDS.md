# Commands and verification evidence

Work directory: `/Users/akuklev/air/pts-rk`.
Scratch: `_build/positive-source-resources-20261108`.
No staging, commit or push was performed. This is dependency-closure acceptance,
not the full repository CI driver.

The [recorded versions](acceptance/versions.log) are Rocq core/runtime 9.2.0
(banner 9.2), Stdlib 9.1.0, Equations 1.3.2+9.2, OCaml 4.14.2 and Dune 3.23.1.
The pinned environment uses `OPAMROOT=/Users/akuklev/.local/share/pts-rk-ci/opam`,
`OPAMSWITCH=pts-rk-ci` and the `pts-rk-ci/bin` path prefix. Git observations use
`GIT_OPTIONAL_LOCKS=0`.

## Development checks

Focused checks used the adapted driver:

```sh
python3 _build/positive-source-resources-20261108/feedback/check.py WORKER LABEL MODULE --seconds 60
```

Explicit `--cache` arguments name authenticated accepted or successful peer
objects; each actual invocation and complete compiler arguments are in its
[attempt record](worker-feedback/attempts.json). Two unchanged prerequisites,
`ContextLookupCodes` and `SerializationBounds`, were warmed separately. These
objects were used only for focused feedback, never in the fresh acceptance build.

All 27 focused/prerequisite attempts have actual retrieval records: 13 successes
(including two prepare-only runs), 11 other failures (including two dependency
failures before compilation), and three 60-second arithmetic timeouts. The
timeouts belong to SourceCompression 03/05/06. Replacing the expanded quadratic
induction with a cap-linear bound and factoring local arithmetic preserved the
closed cubic contract; final SourceCompression 08 passes in 3.969866s.
Final successful labels are SourceInput 01, EnvelopeOrder 01, SourceExecution 01,
SourceResourceBounds 04, EnvelopeGrowth 03, SourceCompression 08 and OutputBounds 05.
The [version map](worker-feedback/version-map.json),
[retrieval inventory](worker-feedback/tool-retrieval-inventory.json) and
[artifact manifest](worker-feedback/manifest.json) retain exact versions and exits.
The sealed summary's `tool_observation_note` contains inherited narrative about
older workers. The [metadata correction](review/worker-feedback-metadata-amendment.md)
rechecks every current receipt: zero gaps, recovery-only results or cached-only
confirmations. Original manifests and evidence remain unchanged.

The proof-free alias fixture initially omitted its required
`--reviewed-candidate-list` argument and failed before fixture/compiler creation
(actual receipt `03a42b`). The unchanged fixture then passed with the flag
(`95b70c`); the failed invocation is retained in the review evidence. No fresh
acceptance check failed or was weakened.

## Fresh acceptance

After exact Dune registration, two independent inventories agree on all 83
public declarations. The frozen snapshot contains 72 source/configuration files
and 14 pristine files, with no compiled objects before launch. Actual dependency
discovery selects 65 sources in four stable libraries; the audit adds one object.
The [sealed runner](runner/README.md) retains configuration, coverage, registration
and authorization records. Its exact commands include:

```sh
python3 _build/positive-source-resources-20261108/audit-runner/run.py fresh
python3 _build/positive-source-resources-20261108/audit-runner/run.py kernel
python3 _build/positive-source-resources-20261108/audit-runner/run.py pristine-build
python3 _build/positive-source-resources-20261108/audit-runner/run.py pristine-kernel
python3 _build/positive-source-resources-20261108/release.py finalize
python3 _build/positive-source-resources-20261108/release.py archive
```

The fresh build uses the new absolute `audit/fresh-build` directory, with two
jobs. Kernel verification is complete recursive `rocq check -o
-bytecode-compiler yes`. Timeouts are 1200 seconds for fresh/kernel and 600
seconds for pristine stages. The raw command records below retain every argument,
absolute path, launch/completion/retrieval timestamp and exit.

| Stage | Exact command | Seconds | Exit | Actual completion |
|---|---|---:|---:|---|
| Fresh source build | [record](acceptance/fresh.command.json) | 77.317187 | 0 | 74058 → 9b9897 |
| Full recursive VM | [record](acceptance/kernel.command.json) | 29.161060 | 0 | 38579 → f2ae7a |
| Pristine build | [record](acceptance/pristine-build.command.json) | 2.982303 | 0 | 2183 → d79ea4 |
| Pristine full VM | [record](acceptance/pristine-kernel.command.json) | 6.226663 | 0 | 83975 → 120ef9 |

Strict finalization (`88cd59`) and archival (`d48816`) also returned exit zero.
The [final report](acceptance/final.json) closes all 83 public reports (194 total),
with 65 exact sources and 66 unchanged checked objects. Complete assumption
inventories equal fresh pristine `723cf2ec61c737ae82ba33d2e7db44f650122b0e`:
inherited dependent functional extensionality only, no unsafe entry or new axiom.

[Strict release](acceptance/release-final.json) preserves all 2366 prior proof
files, core/ZFC, vendor and Git bytes; exactly seven additions give 2373 current
proof files. Dune differs only by the reviewed module/alias insertions, SHA
`153108d0463c3fd65283574cd60dc39871a1350a9db86bc3aac86b73593d49dc`.
Outside delta is zero. The [acceptance manifest](acceptance/manifest.json) has
221 artifacts and the [source map](acceptance/source-map.json) has 86 canonical
references. The independent
[archive review](review/observation-accepted-archive.json) checks all hashes,
reports, actual receipts and preservation. Its first review-script attempt
expected an old receipt wrapper key; the corrected read-only checker verifies
the current wrapper against the exact returned result, retaining the old failure.
No audit or proof evidence was changed.

Final SHA: `04c7a76af332d952fd2fb6c5842bf32042ba604a36f294ec2c9bbc0161b712b2`.
Manifest SHA: `e8011ac3eecc4c95c5687f444c96fa26517f9181419276f5b79110ec9b89de80`.
Release SHA: `dd48667b195cc24e5c90026faaef8bea1bce2094609955071e50557960595e74`.

## Note and PDF

The separate [final note audit](note-final-v3/audit.json) passes:
[build](note-final-v3/build-command.json) 25.088085s (39595→81c744) and
[inspection](note-final-v3/inspect-command.json) 36.206883s (32134→e5fad0), both exit 0
and actually retrieved. Finalization c2405f/archival b1fd9f also return 0.
It retains 35 pages, 64 Rocq + 207 Agda badges,283 local targets among 303 links, and the
three-page MM0 appendix. The 20 remote URLs were not fetched. Exact all-page
comparison with the preceding accepted PDF changes only page 30; the comparison
record, not the inspector's retained legacy page hint, supplies this actual set.
Agent reviewed 1, 29–31, 33–35; root independently reviewed 30, 33–35. No text/formula
clipping was found. All 2373 proofs,34 protected inputs and Git bytes stayed exact.

The first attempt retained a 36-page layout and failed at a hyphenated-word
normalization assertion (wrapper 251/process −5). The second built 35 pages but
was superseded before inspection to explicitly restrict the polynomial result
to stage-one application. Both remain unaccepted, with their actual receipts
and source versions preserved in `note-rejected-v1` and `note-rejected-v2`.
The final 126-word replacement passes unchanged build/inspection/protection
checks. The archive has 42 artifacts/24 hash-verified direct references.

Final TeX SHA: `3bd876de028f2ea7a3f8e189be324bb2b2c8d0cabec564d06017b426476a93f0`.
PDF SHA: `6c5720dc1ddcbb577f9a9179239ae92e28ab0d0149c5e5978e5c6cb8428a76ed`.
Audit SHA: `99efdb753df7007e7e75e07688636a22cc3b2e04b8523d09fd7df59b65c49e75`.
Manifest SHA: `3f637aeb805ff9685f93d444f4a03d6304007097850c14ea291a63d05bcc2fca`.

The [construction](CONSTRUCTION.md), [growth diagnosis](GROWTH.md) and
[next obligations](NEXT.md) delimit the mathematical result; no internal
consistency or native resource admission is claimed. No checker remains active.

The final [current-file checker](review/final-document-check.py) verifies local
document paths, both accepted archives and their canonical references, all live
frozen sources, all prior proofs/configurations/Git, the current PDF and scoped
whitespace. It invokes no compiler and checks neither external URL reachability
nor document anchors. Its result is stored beside the script.

