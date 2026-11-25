# Minimal quotient interpretation

`IdentityQuotientInterpretation.agda` adds an independent universe/El
computed-type signature with identity-substitution points, actual type and
term identity paths, and set truncation. Its guarded term-truncation
constructor has its type-path guard derived outside the recursive signature,
as in the existing literal QIIRT. No native target value occurs in the source
definition. The previous point-only module is unchanged.

The interpretation erases identity actions and proves agreement with native
identity substitution by paths. It defines hProp-valued type graphs,
structurally proves ranked graph typing and totality, then proves
functionality and contractibility of each total type fibre. Computed-type
compatibility, guard translation, El operation preservation, and coherence
of both identity paths follow. The concrete algebra supplies every operation
and law from the actual native normal model; graph totality/functionality
and interpretation compatibility are not assumptions. A `refl` test decodes
a substituted universe using the source's genuine type-identity guard.

These quotient/path cases are checked, not omitted pseudocode. Nevertheless,
the source has no context constructors, general substitutions, products,
application, or El/univ equation. Those and full QIIRT adequacy remain open.
Point-operation preservation is propositional; the source identity actions
are erased, not mapped definitionally to native substitution records.

## Reproduction

Pinned Agda `2.8.0-3d04bac`; Cubical v0.9 commit
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`. Every invocation uses `--safe
--no-default-libraries`, copied sources, isolated config/data, and a 3GiB
heap cap. Attempts 01–04 reuse the preceding fresh 94-module interfaces;
attempt 05 uses `--ignore-interfaces` and rebuilds the entire import closure.
No unsafe pragma, postulate or unsupported indexed match is used.

From the repository root:

```sh
bash docs/direct-r-handoff/verification/combinatory-quotient-laws-2026-10-25/quotient/CHECK.sh NN
bash docs/direct-r-handoff/verification/combinatory-quotient-laws-2026-10-25/quotient/CHECK.sh 05 fresh
bash docs/direct-r-handoff/verification/combinatory-quotient-laws-2026-10-25/quotient/ARCHIVE.sh
```

`NN` is 01–04. The immutable checker driver records the expanded command,
UTC timestamps, exit status, raw output, exact source snapshot and complete
copied-source manifest. No attempt directory is reused. The archive compares
every copied payload byte and excludes generated interfaces and full copied
dependency trees. Worker: `/tmp/pts-rk-identity-quotient.E463Hg`.

| Attempt | Start UTC | Finish UTC | Exit | Outcome |
| --- | --- | --- | --- | --- |
| 01 | 11:39:56 | 11:40:25 | 42 | Direct recursive sethood hides positivity; explicit substitution-family argument also missing |
| 02 | 11:41:20 | 11:41:23 | 42 | Higher-order `cong tyOf` in source guard obscures termination |
| 03 | 11:41:52 | 11:41:55 | 0 | Explicit interval guard: complete graph construction and contractibility, zero warnings |
| 04 | 11:43:08 | 11:43:11 | 0 | Added El and identity-path coherence plus substituted-decoding regression, zero warnings |
| 05 | 11:44:37 | 11:48:41 | 0 | Final source and full import closure, fresh safe check, zero warnings |

All timestamps are 2026-10-25. Attempts 01–02 are retained unmodified.
The accepted fix follows the existing QIIRT's explicit interval-lambda guard;
the source has no weakened positivity or termination settings. The final
242-line public source differs from attempt 04 only in boundary comments
and excerpt markers. Its SHA-256 is
`3d2050dbee1cc1f220bae2f6635b80667a9b9aabac3f02e84232aa91f6a807f7`.

The fresh check took 244 seconds. Its source snapshot matches the frozen
public file byte-for-byte, and all five attempts are archived. The previous
point-only module retains SHA-256
`62a5a4ba1a6b05b962d4e23441a0de1884326f08579aae9cc1b8c0dc53ef782c`.
This worker edited no existing source, aggregate, note or shared handoff.
