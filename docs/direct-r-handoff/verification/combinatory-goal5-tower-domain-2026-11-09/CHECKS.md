# Focused verification

Pinned Rocq 9.2.0 environment from the preceding accepted gate was used.
The normal incremental Dune driver failed before compilation because archived
workspaces expose duplicate pts-rk package declarations. Its complete driver
logs are retained in failed-dune-invocation. No CI script was changed.

Fallback: compile the exact new source in _build/tower-domain-20261109 using
`opam exec -- timeout 60 rocq compile`, mapping PTSrk and
PTSrk.NormalizationComplexity to the preceding accepted fresh-build/default
objects, and PTSrk.SelfConsistency to that new scratch directory. Compile02
exited 0 and printed four closed assumption reports. Existing deprecation
warnings for app_length and Nat.div_le_mono are retained.

Then `opam exec -- timeout 60 rocq check -bytecode-compiler yes` with those
same mappings recursively checked PTSrk.SelfConsistency.PositiveNormalizationTowerDomain.
Kernel session83902 completed exit0 (actual05485c), ending “Modules were
successfully checked”. Compile02 actual65eed6 exited0; the earlier compilation
actualaca33a was feedback before adding trace_resource, not the final source.
This is focused verification against accepted dependencies, not a new exhaustive
fresh-source/pristine acceptance gate. All 2420 prior proof hashes were rechecked
unchanged after this addition. Dune has one new module registration. No PDF
rebuild, staging, commit or push.
