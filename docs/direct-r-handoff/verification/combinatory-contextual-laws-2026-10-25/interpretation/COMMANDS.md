# Contextual structural quotient laws

## Accepted scope

The existing `ContextualGraphInterpretation.agda` is extended additively by
five genuine source path constructors and their native interpretation:
`id-left`, `id-right`, `eta-empty`, `beta-fst`, and `ty-id`.
The primitive pairing guard is unchanged. Hidden source context/declaration
arguments in `beta-fst` are explicit but its signature is the original one.

Type identity is interpreted by the composite of relational-image
pointwise congruence (using native type-substitution identity) and
`image-id`. Totality follows the actual native identity path, with the
displayed proof filled propositionally; functionality is filled through the
same hProp path. All recursive calls use actual constructor children.
The native interpreter, contractible graph fibres, exact ranked computed-type
preservation and reflexive type-substitution preservation are retained.
No target interpreter, graph totality or graph functionality is a premise.

The final source is 347 lines, SHA256
`ff0cee125ea159c37417b84f4d271a1ffadfc2170350a045374f3ff2c22ced11`.
Its executable body is byte-identical to accepted attempt09; only the
scope comment is updated. The fresh check is attempt13.
Final fresh13 PASS: 2026-10-25 14:45:07–14:49:36 UTC,269 seconds,
exit0 and zero warning/error diagnostics. Live, checked and archived source
hashes agree. The complete imported closure was checked with `--safe` and
`--ignore-interfaces`, not merely the modified module against cached imports.

This is still an independently generated structural sub-signature, not the
full `Combinatory` recursor. Associativity, remaining comprehension and
type/term action equations, contextual El-univ/El-sub, and logical
constructors/paths remain unintegrated. Fixed-context decoding quotient
results are not silently imported as these missing contextual laws.

## Toolchain and exact commands

Pinned compiler `/tmp/pts-rk-agda-2.8.0.MvVO53/agda`, version
`2.8.0-3d04bac`, with `optimise-heavily` and `use-xdg-data-home` flags.
Cubical v0.9 at `/tmp/pts-rk-agda-2.8.0.MvVO53/cubical`, commit
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`.

The immutable driver copied into each attempt records the exact expanded
command, isolated `AGDA_DIR`/`XDG_DATA_HOME`, source snapshot and manifest,
UTC start/finish, compiler exit and complete output. It is not edited while
running. No instrumentation failures occurred in this series.
Incremental attempts copy interfaces from the accepted fresh105 tree
`/tmp/pts-rk-combinatory-agda.PiJi5I/source`. Final fresh13 reuses no
interfaces and adds `--ignore-interfaces`. All checks use `--safe`,
`--no-default-libraries`, explicit include paths and `+RTS -M3G -RTS`.

```sh
bash docs/direct-r-handoff/verification/combinatory-contextual-laws-2026-10-25/interpretation/CHECK.sh 01
# Further numbered incremental checks use the same command shape.
bash docs/direct-r-handoff/verification/combinatory-contextual-laws-2026-10-25/interpretation/CHECK.sh 07 incremental verbose
bash docs/direct-r-handoff/verification/combinatory-contextual-laws-2026-10-25/interpretation/CHECK.sh 13 fresh
```

Every attempt resides under `/tmp/pts-rk-context-laws.G9dm9X/NN`; its source,
driver, command, manifest and complete status/log records are archived in
the corresponding `attemptNN` directory here. No caches are archived.

## Attempt ledger

Times are UTC on 2026-10-25. Exit143 is explicit signal15 termination of
the exact compiler child after a resource/time budget, not a type error
or an accepted proof. All stopped logs contained no Agda error diagnostic.

| Attempt | Start | Finish | Exit | Scope/outcome |
| --- | --- | --- | --- | --- |
| 01 | 14:25:41 | 14:26:02 | 0 | Adds only source terminality and native eps uniqueness. |
| 02 | 14:26:20 | 14:26:41 | 0 | Adds left substitution unit. |
| 03 | 14:27:33 | 14:28:10 | 0 | Adds right substitution unit. |
| 04 | 14:29:38 | 14:31:35 | 143 | Isolated direct associativity extension stopped without diagnostic. |
| 05 | 14:30:29 | 14:31:18 | 143 | Redundant associativity + beta-fst probe stopped while04 was pending. |
| 06 | 14:31:35 | 14:32:55 | 143 | Associativity behind external abstract native proof alias; stopped. |
| 07 | 14:32:55 | 14:34:47 | 143 | Same alias candidate with verbosity; stopped. |
| 08 | 14:34:47 | 14:35:21 | 0 | Adds beta-fst to accepted03; all hidden source indices explicit. |
| 09 | 14:35:48 | 14:36:24 | 0 | Adds type identity, hProp graph path, totality and functionality. |
| 10 | 14:36:55 | 14:39:45 | 143 | Literal arbitrary-q beta-snd with generic native variable graph; stopped. |
| 11 | 14:39:45 | 14:42:45 | 143 | Beta-snd helper/motive indices made explicit; stopped. |
| 12 | 14:42:46 | 14:45:07 | 143 | Type composition image path over accepted09; stopped. |
| 13 | 14:45:07 | 14:49:36 | 0 | Final frozen source and complete import closure freshly safe-checked. |

The pinned binary's `--help` says verbosity tracing requires the **debug**
build flag, which this binary lacks. Hence07 produced statistics but no
declaration-level localization. It is not evidence that elaboration reached
or passed any particular clause.

Prior-turn broad timeout attribution had a confound: removing the source
path batch also made native `ranked-path` arguments in public preservation
explicit. This series preserves that successful explicit application and
checks one added source law at a time. It does not infer impossibility from
the current stopped associativity/beta-snd/type-composition candidates.

## Remaining proof-engineering boundary

The next investigation should isolate the native associativity adapter and
the source dependent boundary check separately, then return the accepted
adapter to this same module. A non-debug compiler's silent run does not
identify the bottleneck; the opaque proof wrapper alone did not make the
whole candidate finish within the allotted interval.
If a generic semantic structure/law record is used to reduce native
unfolding, all its ordinary algebra laws must be independently instantiated
by the actual native model. Interpreter totality/functionality must remain
theorems of the graph construction, not new record assumptions. No such
refactor has been performed or claimed here.

The beta-snd candidate retains the original arbitrary computed-type path q.
Its graph follows q, uses the actual native beta path, and reconstructs the
left graph endpoint from a native paired substitution and the child's
type graph/centre. It does not call graph-type on a constructed source
projection. This design remains **unverified**: source10/11 are retained
for narrowing, not promoted as theorems.

For term identity/composition or contextual decoding naturality, do not
reintroduce value-level calls to TyGraph on `snd (tyOf t)` or graph-type on
constructed source terms. Reuse child graph witnesses and native path
helpers. Full logical integration additionally requires structural spine
interpretation rather than recursively interpreting synthesized `run sp`.

Root owns regression additions, aggregate checking, note/README and shared
handoff. This worker changes only the existing interpreter and this ledger;
no original PTS rule, backend proof, build registration or proof premise is
weakened. No commit, push or index mutation is performed.
