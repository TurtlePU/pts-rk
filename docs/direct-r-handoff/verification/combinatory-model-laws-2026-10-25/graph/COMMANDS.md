# Safe computed-type graph interpretation

The additive public module `IdentitySubstitutionInterpretation.agda` proves
a total, functional interpretation of a minimal universe/El signature with
identity-substitution point constructors. Its concrete instance uses the
actual `NormalizedNaturalModel`, in every native normal context. The source
contains no contexts, products, application or quotient path constructors.
It is not the literal `Combinatory.agda` QIIRT or an adequacy theorem.

## Construction and boundary

`TmGraph`, `TyGraph` and `RankedGraph` are recursively defined displayed
families. `graph-type` constructs the graph of a source term's computed type
by induction on the term; it never calls an interpreter recursively at the
synthesized source type. Transport along the source El guard and the graph's
universe case derive the native decoding guard. Separate structural totality
and functionality proofs yield `recTm`, `recTy`, `recType`, `recGuard`, and
the substitution/El operation equations. No totality, functionality or
interpretation compatibility is assumed in the algebra interface.

The generic proof is instantiated explicitly by the existing native model's
operations and established laws. Its unary action is literally substitution
by `M.id`; the two source `sub` constructors are points, not quotient paths
expressing identity. The native identity equations remain available in the
existing model. The new small code-projection tests concern univ/El, while
`recType` and the two substitution equations cover arbitrary nested source
substitutions. These are not whole-record definitional equality claims.

This closes the previously tested minimal identity-substitution recursion
gate, not the full QIIRT interpreter. Extending the graphs to dependent
contexts, general substitutions, products, application and every quotient
path remains a separate construction; source completeness and reflection
are not consequences of this minimal result.

## Exact checking

Pinned Agda `2.8.0-3d04bac`; Cubical v0.9 commit
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`. Every checker invocation uses
`--safe --no-default-libraries`, copied sources and isolated configuration
and data directories. Incremental probes reuse only the earlier fresh
90-module aggregate interfaces. Fresh checking uses `--ignore-interfaces`.
No unsafe termination option, new postulate or unsupported indexed match
occurs in the public module.

Commands from the repository root:

```sh
bash docs/direct-r-handoff/verification/combinatory-model-laws-2026-10-25/graph/CHECK.sh NN
bash docs/direct-r-handoff/verification/combinatory-model-laws-2026-10-25/graph/PUBLIC-CHECK.sh 05
bash docs/direct-r-handoff/verification/combinatory-model-laws-2026-10-25/graph/PUBLIC-CHECK.sh 06
bash docs/direct-r-handoff/verification/combinatory-model-laws-2026-10-25/graph/PUBLIC-CHECK.sh 07 fresh
bash docs/direct-r-handoff/verification/combinatory-model-laws-2026-10-25/graph/ARCHIVE.sh
```

`NN` is 01–04. The immutable drivers contain exact worker paths. Every
attempt retains its expanded command, start/end UTC timestamps, numeric
exit status, raw log, source snapshot and copied source manifest. Attempt
directories are never reused. Archive copying compares every retained byte;
compiled interfaces and full dependency source copies are excluded.

| Attempt | Start UTC | Finish UTC | Exit | Result |
| --- | --- | --- | --- | --- |
| 01 | 10:57:38 | 10:58:59 | 251 | Direct native-indexed graph exhausted the 3GiB heap cap |
| 02 | 10:59:55 | 10:59:57 | 42 | Generic algebra version had a constructor/name clash |
| 03 | 11:00:28 | 11:00:31 | 42 | Indexed graph: unsolved path endpoints and unsupported indexed matching warnings |
| 04 | 11:01:41 | 11:01:44 | 0 | Displayed-family graph, totality/functionality/computed typing, actual native instance |
| 05 | 11:03:26 | 11:05:45 | 143 | Two redundant native identity aliases deliberately interrupted during slow elaboration |
| 06 | 11:05:22 | 11:05:25 | 0 | Final public source, including guard translation and El equation; zero warnings |
| 07 | 11:05:45 | 11:09:30 | 0 | Final public source and complete import closure, fresh safe check; zero warnings |

All times are on 2026-10-25. Attempt 05 is an intentional diagnostic
interruption, not a reported termination failure; see `INTERRUPTION-05.md`.
The public source has 187 lines and SHA-256
`62a5a4ba1a6b05b962d4e23441a0de1884326f08579aae9cc1b8c0dc53ef782c`.
Fresh attempt 07 used no dependency interfaces. Its frozen source matches
the public file byte-for-byte; all seven evidence snapshots and logs are
archived without generated compiler caches. No preceding source body,
aggregate registration, note or shared handoff was edited by this worker.
