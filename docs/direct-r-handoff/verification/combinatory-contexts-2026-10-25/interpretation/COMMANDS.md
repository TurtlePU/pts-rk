# Contextual displayed interpreter

## Accepted source and precise scope

`ContextualGraphInterpretation.agda` is an independent generated contextual
universe/decoding sub-signature, not a replacement for `Combinatory` or the
original PTS typing judgment. Its point constructors include dependent
context extension, identity/composition/terminal substitutions, guarded
pairing, both projections, universe/decoding and general substitution of
types and terms. Source equations are **U-sub and set truncation only**.
Category/comprehension equations, type/term identity/composition, El-univ,
El-sub, products, application and the combinator equations are not yet
integrated here. Prior fixed-context quotient modules remain unchanged.

The mutual interpreter has the actual `NormalizedNaturalModel` as target.
It proves graph totality and functionality rather than requiring either as
a model field. `total-contractible` gives contractible total graph fibres;
`type-preservation` gives the exact computed ranked-type equality;
`substitution-preservation` computes by reflexivity. Pairing guards follow
from a transported child graph witness and image functionality. The
substitution clause for term typing transports only a **native** Sigma
equality and reuses the child's graph witness; it does not recursively
interpret a synthesized source type. No unsafe flags, postulates, holes or
termination overrides are used.

Frozen final source: 310 lines,
SHA256 `11e74bff41ce4fa9e825275d0960d37a26875adee25a4d0f5ea518ed2f40f25a`.
The accepted pre-extension core11 is independently frozen at
`89d7ad60504246a2c5600c7a7dda89e9818098fa82c77160f8a9979aa4cfb137`.
Final attempt16 freshly checked the frozen source and every imported module
with `--safe --ignore-interfaces`, 13:57:38–14:01:37 UTC (239 seconds), exit0,
zero warnings or errors. The archived and live source hashes agree.

## Toolchain and commands

Agda `/tmp/pts-rk-agda-2.8.0.MvVO53/agda`, version `2.8.0-3d04bac`,
`optimise-heavily` and `use-xdg-data-home` build flags.
Cubical v0.9 at `/tmp/pts-rk-agda-2.8.0.MvVO53/cubical`, commit
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`.

`CHECK.sh NN` creates a new immutable attempt directory under
`/tmp/pts-rk-context-graph.zMRhfL`, copies all source files, then copies the
fresh101 interfaces from `/tmp/pts-rk-combinatory-agda.fwZHwv/source`.
`CHECK.sh NN fresh` uses no copied interfaces and adds `--ignore-interfaces`.
Both use isolated `AGDA_DIR` and `XDG_DATA_HOME`, `--safe`,
`--no-default-libraries`, explicit include directories, and `+RTS -M3G -RTS`.
The full expanded command and source manifest are archived per attempt.
The command-text records omit the driver's insignificant final separator
space; argument tokens, raw logs and source snapshots are unchanged.
The third optional argument `verbose` adds `-v tc.decl:10`.

The final check was invoked with:

```sh
bash docs/direct-r-handoff/verification/combinatory-contexts-2026-10-25/interpretation/CHECK.sh 16 fresh
```

## Attempts

All timestamps below are UTC on 2026-10-25. Each `attemptNN` contains the
immutable source, raw log, expanded command, source manifest and available
status/timing files. Terminated probes are not accepted results.

| Attempt | Start | Finish | Exit | Outcome/change |
| --- | --- | --- | --- | --- |
| 01 | 13:26:55 | 13:27:19 | 42 | Termination fails at constructed U-sub graph predicate. |
| 02 | 13:30:07 | 13:30:30 | 42 | External native U graph path; synthesized source fstS remains. |
| 03 | 13:32:06 | 13:32:29 | 42 | Native ranked pack; constructed setTm motive remains. |
| 04 | 13:33:38 | 13:34:01 | 42 | Native tm square; constructed setTy total fibre remains. |
| 05 | 13:34:22 | 13:34:44 | 42 | Explicit native Sigma square; generic source transport motive remains. |
| 06 | 13:35:43 | 13:36:11 | 42 | Explicit guard-path interval; constructed U-sub uniqueness fibre remains. |
| 07 | 13:36:53 | 13:37:21 | 42 | External functional-prop; outer source fstS graph motive remains. |
| 08 | 13:38:44 | 13:39:10 | 42 | Native RankedFiber; outer synthesized subRanked graph motive remains. |
| 09 | 13:41:12 | 13:41:36 | 42 | Native Sigma graph-image removes termination cycle; only implicit metas remain. |
| 10 | 13:42:08 | 13:42:31 | 42 | Source context explicit; one native ranked-path endpoint meta remains. |
| 11 | 13:43:01 | 13:43:23 | 0 | Entire mutual core passes safely. |
| 12 | 13:51:31 | before 13:54:30 | compiler TERM / wrapper 2 | Broad category/type-law extension stopped; driver-tail recording failure, detailed separately. |
| 13 | 13:54:14 | 13:55:20 | 143 | Identical broad source with declaration verbosity, stopped without diagnostic. |
| 14 | 13:55:21 | 13:56:36 | 143 | Category + beta-fst + public preservation, no new type laws; stopped without diagnostic. |
| 15 | 13:56:36 | 13:56:57 | 0 | Core plus exact public preservation passes safely. |
| 16 | 13:57:38 | 14:01:37 | 0 | Final fresh check, isolated configuration and no reused interfaces. |

Attempts01–08 also report a U-sub boundary mismatch after termination has
already failed; the first termination diagnostic, not that consequent
blocked reduction, guided each correction. Attempt11 was preceded by one
misspelled ledger-path invocation (`2026-1025` rather than `2026-10-25`),
which exited127 before starting Agda or creating an attempt.

Attempt12's compiler termination was deliberate. Editing its still-running
driver was an instrumentation error; see `attempt12-termination.md` for
the exact distinction between observed compiler signal and shell exit.
The end time was not captured and is deliberately not reconstructed.

## Next boundary

Source category/typing laws in attempts12–14 are **unverified candidates**,
not evidence for an impossibility or a semantic counterexample. Isolate one
source path constructor at a time, with fully explicit native context/rank
arguments, and bound endpoint elaboration before enlarging the SCC.
For El-sub, the endpoint guard for synthesized `subTm t σ` must be unfolded
to the existing native `graph-image` of the child `t`; a fresh recursive call
to `graph-guard` on the constructed source term is not justified by the
accepted termination argument. Every hProp path/square motive must likewise
be expressed using child graphs and native operations, not the freshly
constructed source path. Full logical integration also needs a structural
spine/application interpreter: blindly calling `recTm (run sp)` recreates
the synthesized-source recursion problem.

No existing formalization, original PTS rule, shared handoff or paper source
was changed by this worker. Root owns independent contextual regressions
and the aggregate/note integration.
