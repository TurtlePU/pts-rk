# Associativity isolation (25 October 2026)

Attempts01–13 changed no public source: the contextual interpreter remained
the prior 347-line file, SHA256
`ff0cee125ea159c37417b84f4d271a1ffadfc2170350a045374f3ff2c22ced11`.
Independent beta-snd work then supplied the checked 390-line extension, with
two further comment markers added by the root agent. The materially different
Composition abstraction in attempts14 onward builds on that accepted source.

## Toolchain and reproduction

- Compiler: `/tmp/pts-rk-agda-2.8.0.MvVO53/agda`, version
  `2.8.0-3d04bac`, `optimise-heavily` and `use-xdg-data-home` flags.
- Cubical: `/tmp/pts-rk-agda-2.8.0.MvVO53/cubical`, commit
  `b150186d2544e7efeddd31e5d14a8b9ecbb100f7` (v0.9).
- Prior fresh106 interfaces: `/tmp/pts-rk-combinatory-agda.p4q5Sw/source`.
- Isolated workspace: `/tmp/pts-rk-context-assoc.DIc2DP`.
- Ordinary invocation: `bash check01.sh NN ModuleName` in that workspace;
  interactive invocation: `bash check-interactive.sh NN ModuleName`.
  Final fresh invocation: `bash check-fresh.sh 17 ContextualGraphInterpretation`.
  Each attempt retains its immutable driver, exact expanded compiler command,
  copied target source, source manifest, output, timestamps and exit status.
  Full copied source trees remain in the named temporary attempt directories.
- Every compiler command uses `--safe --no-default-libraries`, the pinned
  Cubical include directory, an isolated source/config/data directory, and
  `+RTS -M3G -RTS`. Sources also enable `--cubical --guardedness`.
- Interactive attempts use `--interaction-json --interaction-exit-on-error`
  and the exact `IOTCM ... Interactive Direct (Cmd_load ... [])` command in
  `input.txt`. A process exit of zero is NOT sufficient for success: the log
  must contain `checked:true` and empty errors, goals and warnings. Attempt09
  is a concrete counterexample to relying on the process exit alone.

## Attempts

All times are UTC on 2026-10-25. Stopped attempts received SIGTERM at the
identified child compiler PID; the unmodified driver recorded exit143.

| Attempt | Target / change | Start–finish | Result |
| --- | --- | --- | --- |
| 01 | NativeAssocProbe: explicit M.comp equality type, direct native theorem | 15:04:54–15:06:49 | stopped,143 |
| 02 | SourceAssocProbe: source signature plus assoc, no interpreter | 15:05:08–15:05:10 | pass,0 |
| 03 | First interactive driver | not instrumented | shell failure,1; compiler never started |
| 04 | NativeAssocProbe, interactive localization | 15:06:04–15:07:14 | stopped,143 |
| 05 | NativeAssocExplicit: all native length/context arguments explicit | 15:06:48–15:09:33 | stopped,143 |
| 06 | NativeAssocPointwise: interval-eta-expanded explicit equality proof | 15:07:30–15:09:56 | stopped,143 |
| 07 | NativeAssocImages: project native theorem to images, then sub-path | 15:09:32–15:11:04 | stopped,143 |
| 08 | NativeAssocInferred: transparent native proof with inferred type | 15:10:11–15:10:13 | pass,0; checked:true, no warnings/goals |
| 09 | Full source with abstract inferred native adapter | 15:11:03–15:12:09 | rejected; process0 but missing abstract signature/unsolved constraints |
| 10 | Full source with abstract adapter typed by InferredType of proved result | 15:13:05–15:15:02 | stopped,143 |
| 11 | NativeAssocDirectType: abstract native adapter, explicit NS.composeNF type | 15:13:47–15:13:50 | pass,0; checked:true, no warnings/goals |
| 12 | Full source with independently checked adapter11 | 15:14:29–15:16:31 | stopped,143 |
| 13 | As12, recSub composition spells the same NS.composeNF operation directly | 15:16:30–15:19:26 | stopped,143 |
| 14 | NativeCompositionProbe: four-field ordinary semantic algebra and actual native instance | 15:23:55–15:24:08 | pass,0; checked:true, no warnings/goals |
| 15 | Full source, Graph parameterization, native specialization and public reexport | 15:24:33–15:25:24 | pass,0; checked:true, no warnings/goals |
| 16 | Final431, ordinary batch check after scope-comment cleanup | 15:26:06–15:26:55 | pass,0; no warnings |
| 17 | Final431, fresh batch check with --ignore-interfaces | 15:26:25–15:31:03 | pass,0; 35 project modules, no warnings |

Attempt03's copied malformed driver and `INFRASTRUCTURE.md` are retained.
Its overescaped shell continuation failed before timestamp/compiler setup;
no invented start/end timestamp or compiler result is attributed to it.

## Established boundary

The independent source associativity constructor is accepted, with the same
four generated contexts and three substitutions as the literal source law.
The native theorem is also accepted independently, with no theorem premise:
adapter11 uses `NormalizedSubstitution.associative`, its original wellformed
contexts, and the actual `NormalizedNaturalModel` contexts/substitutions.
The context order is reversed because native SubNF and model Sub have opposite
index conventions; the equality itself is not reversed.

Interactive highlighting narrows attempts04/05 to the final conversion of
the native theorem application against its explicit M.comp equality type.
All individual arguments are checked first. Attempt06 advances through the
body but does not complete declaration checking. Attempt07 reaches projected
image congruence. Inference without a restated type (08), or restating the
type with literal NS.composeNF endpoints (11), completes immediately.

Attempts10/12/13 elaborate all displayed-interpreter mutual clauses and then
remain active after the final pair-guard clause. No accepted source recursor
with associativity resulted from those direct-adapter attempts. The trace
does not identify the exact remaining
checker phase, so this is not labelled a termination-check failure, a
category-law impossibility, or a kernel rejection. The capped attempts prove
neither that the intended recursion fails nor that it eventually succeeds.

## Accepted composition abstraction

Attempts14–16 implement the materially different route: parameterize the
interpreter over four ordinary semantic fields (composition, its left/right
unit laws, and associativity), with M.Con and M.Sub fixed. The current source
has no type/term composition path yet, so no action-composition field is
required for this milestone. Displayed type graphs, pairing, arbitrary
beta-snd guards, U-sub and ty-id remain unchanged apart from module nesting.

The native record is constructed using literal NS.composeNF and the existing
native unit/associativity proofs. Its instance is checked independently in14.
The Source signature remains outside Graph; all graph totality, functionality,
contractibility and computed-type preservation results are then proved inside
Graph, not fields of the semantic record. Finally, Native = Graph native is
publicly reexported, preserving the previous API and native point computation.
The source adds its genuine associativity path and the interpreter handles it
with the supplied, independently realized ordinary semantic law.

The integrated431-line source is frozen at SHA256
`c9be0e204c34d66b3d73826f74c987c30cd576d15f9de95395c39995eee5d209`.
Its ordinary final check16 passed in 49s with zero warnings. Fresh check17 used
`--ignore-interfaces` and passed in 278s, checking 35 project modules with zero
warnings/errors. Live source and the final fresh snapshot have the same hash.
Independent read-only review of the concrete instance, source guards, graph
proofs and public reexport passed; the root records that review separately.

No source guards were strengthened, and no totality/interpretation theorem
was assumed. This remains an independent contextual structural sub-signature,
not a recursor for every constructor/path of Combinatory. Remaining source
comprehension/action/decoding and logical equations stay open. Adding source
type/term composition paths will require separately realized ordinary action
laws for the semantic composition record; those cannot be silently assumed
from its category laws. A direct raw-image associativity proof was not needed.
