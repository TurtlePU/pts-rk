# Literal dependent-S instantiation

Final source: `theories/CombinatoryLogic-rk/agda/CombinatorySLogical.agda`,
345 lines; SHA256
`2e2a4e5035b06a0047f03fd69305d2ca8ace1a9b9442eea49e978a35e2f75f67`.

Acceptance run **23** passed with exit 0, no warnings, from
2026-10-24 07:38:25 to 07:38:49 UTC. It uses pinned Agda
2.8.0-3d04bac, Cubical v0.9 commit
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`, isolated `AGDA_DIR` and
`XDG_DATA_HOME`, `--safe --no-default-libraries --ignore-interfaces`, and a
2 GiB RTS heap cap. The exact command, environment setup, versions, status,
raw output, complete project-source snapshot, and source checksums are in
`23/`. This checks the new module and its transitive imports, not all project
modules; the parent checkpoint records the separate aggregate audit.

## Checked result and scope

`Generic.codomain-square` proves the dependent substitution square for
`C x (g x)`; `Generic.rhs-type` gives the exact template result type of
`f x (g x)`. `Generic.Instance` constructs all six applications of the actual
literal `S-guarded` atom, derives their types by telescope substitution,
reindexes the independently typed right-hand side, and constructs the
literal `beta-S` endpoint guard before invoking that constructor.

The public `Arguments a b c Γ` is `Sub Γ Ω`, where Ω is the original
`A,B,C,f,g,x` telescope. `applyS`, `distributeS`, and `applyS-beta` instantiate
all annotation guards internally with the existing `SCanonical` proofs.
Thus `applyS-beta` has no result-typing, beta-guard, source-product-injectivity,
or semantic-uniqueness premise. It is a propositional equality in the full
typed fibre, not a definitional beta rule. It concerns the constructed
canonical applications, not uniqueness of every arbitrary source `Ap`
certificate, and does not construct the pending full literal-QIIRT recursor.

## Main attempts

Each numbered folder contains its immutable driver, exact command, UTC
start/end/exit status, raw output, target source, transport dependency, and
hashes of all project sources available to that run. Runs 01–22 were
incremental diagnostic checks with copied baseline interfaces; 23 ignores
all interfaces. No running driver was edited.

| Runs | Outcome |
| --- | --- |
| 01 | Exit 0: initial canonical dependent square and typed right-hand side. |
| 02, 03, 05, 06, 07 | Exit 130: explicitly interrupted expensive elaboration. |
| 04 | Exit 42: incorrect order of named implicit arguments in a helper clause. |
| 08–11 | Exit 143: explicitly terminated expensive elaboration. |
| 12 | Exit 42: `subTm`'s source-context implicit must precede its target-context implicit. |
| 13–18 | Exit 143: explicitly terminated expensive elaboration. Run 16 additionally tested `--syntactic-equality=10`; this option is not used by the final source/check. |
| 19 | Exit 42: nested `Result` declaration clashed with the enclosing declaration. |
| 20 | Exit 42: `fst-natural` needed the opposite orientation in the projected function path. |
| 21 | Exit 0: complete public `applyS-beta`. |
| 22 | Exit 0: final cleaned source, 07:38:05–07:38:07 UTC. |
| 23 | Exit 0: fresh acceptance check, 07:38:25–07:38:49 UTC. |

The successful presentation keeps the seven annotation guards as explicit
parameters of the internal generic proof and builds the six-step spine with
an abstract source context Γ. Only the final public interface specializes
the already-checked proof at the canonical guards. This avoids expensive
conversion of fully expanded canonical paths in the six-variable context;
no typing or equality rule is weakened.

## Prefix and verbosity diagnostics

`probeA`–`probeN` preserve exact diagnostic target sources, raw logs, and
full source manifests. Each prefix diagnostic adds the deliberate ill-typed
marker `breakpoint : Nat; breakpoint = empty`. Exit 42 at that marker means
the preceding declarations were checked; it is not acceptance of the file.
No such marker occurs in the final source.

For each probe letter L, the exact invocation was:

```sh
env AGDA_DIR=/tmp/pts-rk-s-logical.mY32mo/R/config \
  XDG_DATA_HOME=/tmp/pts-rk-s-logical.mY32mo/R/data \
  /tmp/pts-rk-agda-2.8.0.MvVO53/agda --safe --no-default-libraries \
  -i /tmp/pts-rk-s-logical.mY32mo/probeL \
  -i /tmp/pts-rk-agda-2.8.0.MvVO53/cubical \
  /tmp/pts-rk-s-logical.mY32mo/probeL/CombinatorySLogical.agda \
  +RTS -M2G -RTS > /tmp/pts-rk-s-logical.mY32mo/probeL.log 2>&1
```

Replace L and R according to this table. These interactive prefix probes
did not separately capture UTC start/end timestamps. Their exact outcomes
were read from the completed execution sessions; they are diagnostic only.

| L | R | Exit |
| --- | --- | --- |
| A | 06 | 130, interrupted |
| B, C | 06 | 42 at deliberate marker |
| D, E | 07 | 42 at deliberate marker |
| F, G | 09 | 143, terminated |
| H | 13 | 143, terminated |
| I | 13 | 42 at deliberate marker |
| J | 13 | 143, terminated |
| K, L | 17 | 42 at deliberate marker |
| M, N | 17 | 143, terminated |

Two verbosity probes rechecked the immutable `03/source` target with its
`03/config`/`03/data` environment and the same command as 03, adding
respectively `-v tc.decl:10` and `-v tc:10`. Both were interrupted with exit
130; their logs are in `verbosity/`. Neither produced useful declaration
tracing in this compiler build; no separate UTC timing was captured.

`projection/source.agda` was checked independently with exit 0 by:

```sh
env AGDA_DIR=/tmp/pts-rk-s-logical.mY32mo/04/config \
  XDG_DATA_HOME=/tmp/pts-rk-s-logical.mY32mo/04/data \
  /tmp/pts-rk-agda-2.8.0.MvVO53/agda --safe --no-default-libraries \
  -i /tmp/pts-rk-s-logical.mY32mo \
  -i /tmp/pts-rk-s-logical.mY32mo/04/source \
  -i /tmp/pts-rk-agda-2.8.0.MvVO53/cubical \
  /tmp/pts-rk-s-logical.mY32mo/SProjectionProbe.agda +RTS -M2G -RTS
```

The execution tool reported 0.609458958 seconds and only the standard
`Checking SProjectionProbe (...)` line. It did not capture separate UTC
timestamps or a raw log file; this is not fresh acceptance evidence.

`s-unfold/` is the collaborating agent's self-contained, checksum-verified
diagnostic bundle. It isolates the canonical `typeOfS`/expanded-telescope
conversion cost and preserves its own exact commands and outcomes. It is
not imported by the final formalization. No new axioms, unsafe options,
source equations, original constructors, or existing source files were
added or changed by this task.
