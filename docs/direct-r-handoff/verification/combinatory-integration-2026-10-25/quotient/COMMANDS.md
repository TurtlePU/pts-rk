# Universe/decoding quotient interpretation

`UniverseQuotientInterpretation.agda` extends the independent minimal
computed-type source signature with its genuine equation
`El zero (univ r) (univType r) = U r`. Source contexts, general substitutions,
products and application remain absent. The prior point and identity-quotient
modules are unchanged. No target normal value occurs in the source definition.

The displayed type graph takes values in `hProp`. Its decoding/universe path
is constructed using `hPropExt` and the actual semantic `El-univ` law, with
guard independence derived from ranked-type sethood. Structural graph typing
supplies decoding guards; structural totality supplies related semantic types;
functionality makes their total fibres contractible. The resulting computed-
type compatibility is derived after these constructions, not assumed.
`El-univ-coherence` computes by `refl` to the semantic decoding path with the
guard obtained from graph typing. The concrete `native` algebra uses
`NormalizedNaturalModel`; `decode-univ-path` checks the underlying-code path,
and `decode-sub-code` exercises a genuine source identity guard.

The model record adds only the target algebra's decoding/universe law to the
previous semantic signature. Graph existence, uniqueness, totality,
interpretation compatibility and path preservation are not record fields.
No postulates, unsafe flags, termination overrides or replacement typing
relations are used. This is not a full interpreter of `Combinatory.agda`.
Identity actions are still erased and compared propositionally with native
identity substitution; the new decoding/universe source path is interpreted
by the actual native equation, not ignored.

## Commands and evidence

Pinned Agda `2.8.0-3d04bac`; Cubical v0.9 commit
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`. Every invocation uses
`--safe --no-default-libraries`, copied source files, isolated configuration
and data directories, and a 3GiB heap cap. Attempts 01–04 reuse the preceding
fresh 98-module interfaces. Attempt 05 uses `--ignore-interfaces` and rebuilds
the entire import closure. The immutable checker records exact expanded
commands, UTC times, compiler exit status, raw logs, changed-source snapshots
and complete copied-source hashes. No attempt directory is reused.

```sh
bash docs/direct-r-handoff/verification/combinatory-integration-2026-10-25/quotient/CHECK.sh NN
bash docs/direct-r-handoff/verification/combinatory-integration-2026-10-25/quotient/CHECK.sh 05 fresh
bash docs/direct-r-handoff/verification/combinatory-integration-2026-10-25/quotient/ARCHIVE.sh
```

`NN` is 01–04. The archive compares every copied payload byte and excludes
generated interfaces and full copied dependency trees. Its worker is
`/tmp/pts-rk-universe-quotient.sCDqGk`; the cached reference interfaces are
`/tmp/pts-rk-combinatory-agda.LXHMZd/source`.

| Attempt | Start UTC | Finish UTC | Exit | Outcome |
| --- | --- | --- | --- | --- |
| 01 | 12:17:06 | 12:17:08 | 42 | Unsolved hProp endpoint metas in the universe/decoding graph path |
| 02 | 12:17:51 | 12:17:53 | 0 | Explicit hProp endpoints; full graph totality/functionality and native instantiation, zero warnings |
| 03 | 12:23:02 | 12:25:14 | 143 | Optional all-native-substitution naturality probe stopped after 132 seconds, no compiler diagnostic |
| 04 | 12:25:14 | 12:25:16 | 0 | Final equation coherence and concrete path regression, zero warnings |
| 05 | 12:25:40 | 12:29:07 | 0 | Frozen source and full import closure, fresh safe check, zero warnings |

All times are 2026-10-25. Attempt 01 was fixed by naming `DecodeProp`/`UProp`
and supplying explicit `TypeOfHLevel≡` endpoints, without changing the
mathematics. Attempt 03 was a discretionary elaboration bound, not a proof
rejection: `kill -TERM 27427` stopped the compiler and the driver recorded
exit 143. Its source and logs are retained; its unverified naturality module
is absent from the final public source. Attempt 04 confirms that the accepted
equation-coherence endpoint and regression themselves check in two seconds.

The fresh check took 207 seconds. Its snapshot is byte-identical to the frozen
290-line public source, SHA-256
`09b1733068fc3e3ba3479b961d799e77635934248e9065a4f312fc048a6436c3`.
All five attempts are archived. This worker edited no existing public source,
aggregate, paper or shared handoff document.

## Next literal-source dependency test

The remaining issue is not a missing proof of this minimal source's
`El-univ` equation. It is the simultaneous interpretation of the literal
source context, substitution, type and term constructors and all their paths.
In particular, `recCon (ext' Γ A)` must obtain a semantic type by `totalTy A`;
the source `setCon` paths then require dependent transport in all remaining
motives. Native context adequacy does not provide this source recursor.

A concrete next experiment is one mutual block containing `recCon`, `recSub`,
`recTm`, a proposition-valued `TyGraph`, structural `totalTy`, and graph typing.
For a literal source `subTy' A σ`, use the truncated relational image

```text
Related (subTy' A σ) C
  = ∥ Σ B. Related A B × (C = M.subTy B (recSub σ)) ∥
```

rather than immediately choosing `recTy A`. The latter definition, when
graph typing processes `subTm' t σ`, reintroduces the prohibited recursive
call on the synthesized `snd (tyOf t)`. The relational image instead uses the
already constructed graph witness for `t`. Its identity/composition paths
should follow by hProp equivalences from the native laws; functionality can
eliminate the truncation into target type equality and use child
functionality. Literal pairing must derive its target guard from graph typing
and functionality, not accept the compatibility theorem as a premise.

This is a dependency arrangement to test, not a checked full recursor. The
context-indexed mutual block, dependent quotient paths, products, guarded
application, literal atom classifiers and beta laws must all be checked.
More closed-source naturality statements alone do not discharge that gate.
