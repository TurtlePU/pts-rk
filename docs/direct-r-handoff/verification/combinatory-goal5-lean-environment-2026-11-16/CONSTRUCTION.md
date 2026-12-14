# Hereditary and readback output fields

**Step 2 remains open.** The new results close the normal-output coverage gap,
including fresh binder variables and substitutions that expose a lambda.

`NormalizedLeanCoverage.coverage` compares every actual hereditary output
witness with the normal result of the substituted INPUT lean memory. Its
`bounded_fields` theorem gives the full field maximum
`max(B, tower(S r, 2*M*K+2))`, with target-context bound B, input memory bound M,
and image-memory bound K. `single_fields` constructs the beta instance.

`NormalizedLeanReadback.readback_coverage` handles raw input subjects and any
actual normal readback output. Its `bounded_fields` theorem gives
`max(B, tower(S R, 2*M+2))`, where R bounds the input allowance. It does not use
expanded output proof size as tower height.

The enriched environment resource retains the substituted variable TYPE.
`lifted_coverage` constructs that payload at a fresh binder; old images weaken
literally. `single_coverage` uses the canonical argument and bare old variables.
`MemoryNormalResults` compares final normal memories without simulating
independently reduced duplicate payloads. Its existence-of-passes argument is
qualitative and does not set the quantitative tower height. Application results
may use different pass counts for each child and the parent.

Five added modules preserve every prior proof file, original source/checker
rule, producer, PTS typing rule, and A/C/J formula. The note/PDF and CI are
unchanged. There are no new axioms, admissions or assumed target conclusions.
Fresh acceptance and the exact preserved Git state are in [CHECKS.md](CHECKS.md).

Remaining: bound RAW substituted output witnesses, compose original-source
field/scope/code/work bounds through all actual producer calls, and construct
actual EA bounded soundness and literal fully relativized C^(2S) deductions.
The [next proof design](support/NEXT.md) gives a concrete composition lemma for
normal metadata inside raw substitution; it is explicitly unproved here.
