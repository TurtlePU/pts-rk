# Checking the internal consistency witness

The main construction is the dependent pair in [Witness.v](rocq/FiniteReflection/Witness.v). Its first projection is a closed annotated PTS-rk term. Its second projection derives the original empty-context typing judgment at the finite-diagram interpretation of the consistency sentence. The construction takes classical double-negation elimination as an explicit metatheoretic argument.

[Use.v](rocq/FiniteReflection/Use.v) connects this judgment to the checker. For any number and accepting trace for a proof of Bottom, `application` types an application of a corresponding refutation to that same witness at Bottom. [Trace.v](rocq/FiniteReflection/Trace.v) identifies the checker predicate and carries out its finite-diagram interpretation. The [paper](../../internal-consistency/Internal-consistency.pdf) explains the construction and gives the verbatim theorem statements.

## Build the proof

Use OCaml 4.14.2, Rocq Core 9.2.0, Stdlib 9.1.0, Equations 1.3.2+9.2 and GNU Make. Run the following in this directory with that switch active.

```sh
make -j4
make check
```

The first command compiles the dependencies of `FiniteReflection.Use` from source. The second runs the independent Rocq kernel checker on the dependency closure. Reduce the parallelism on machines with limited memory. The load paths preserve the logical names of the checked libraries. The [kernel sources](kernel/) define the annotated syntax, ranks and typing judgment used throughout. The [formalization of arithmetic R](rocq/Interpretation_of_R/) and [self-consistency development](rocq/PTSrk/SelfConsistency/) feed into the seven [final modules](rocq/FiniteReflection/).

## Pakhomov companion results

The paper also quotes two theorems from the earlier Hw formalization. Their original source and dependency closure have a [separate build](pakhomov/) using Rocq Core 9.0.1, Stdlib 9.0.0 and OCaml 4.14.2. Activate that switch and run:

```sh
make -C pakhomov -j4
make -C pakhomov check
```

The [reverse translation](pakhomov/rocq/Hw/EAHReverseTranslation.v) and [internal consistency theorem for the weak set theory](pakhomov/rocq/Hw/HConsistencyNativeComplete.v) are the companion entry points. Their [source hashes](pakhomov/source-sha256.json) match the original Hw release manifest at SHA-256 `bab80491ed345bd5d41e91483d96203736ccb4027c9421ed8d5e2a71c397520b`. The PTS-rk proof builds its own Rocq 9.2-compatible subset of Hw. The two builds can be checked independently.

The vendored first-order libraries carry their upstream license and revision information in the corresponding `Undecidability` and `FOL` directories.

## Verification of the published sources

The final PTS-rk audit loaded 5,360 objects, including 211 toolchain libraries, and checked all 13 marked declarations. The global assumption inventory matched the pristine toolchain comparison. The distributed theorem retains its explicit classical parameter. For this release the seven final modules were recompiled from the published sources, using hash-verified dependency objects, and kernel-checked again. The two companion theorems are reproduced from the separate verified Hw release. The commands above are the full source rebuilds.
