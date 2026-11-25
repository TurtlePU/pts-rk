# Source-initialized typing memory and actual substitution

**Step 2 is still open.** This checkpoint initializes a retained carrier in
original binary source length and tracks actual certificate substitution and
literal dependent beta. It does not supply the full auxiliary simulation or
an EA bounded-soundness/C^(2S) deduction.

`CertificateClassifierGrades.execute_grades` bounds the original worker's
literal output grade and certificate ranks by R+1, given literal input/context/
environment ranks at most R. This bound is independent of proof depth: lambda
classification increments the written domain grade, not the recursive result.
Conversion-span support remains a different quantity.

`CertificateNativeSafety` derives original RankSafe for the subject at R+1
and its type at R+2. `CertificateTypingMemory` retains every subject/type of
every original typing premise, proves erasure and native memory safety at R+2,
and normalizes this decoration in R+3 rounds. Its size is bounded cubically
in certificate mass. Conversion-code interiors are not claimed as typing
fields; their actual codes and checking work have separate accepted bounds.

`CompiledMemoryInitialization` instantiates these results on the ACTUAL binary
compiler output. With L the original binary length, its memory normalizes in
L+4 rounds and every descendant has size at most tower(4L+13,L+35), hence
tower(5L+48,2). Supplied-tower and fixed-small-input corollaries are proved.

`MemoryPruning` discards retained payloads while preserving erasure. Renaming,
replacement, application, complete passes and rounds preserve this relation;
normality and descendant size bounds pass to pruned memories.
`CertificateMemorySubstitution.replaced` relates the ACTUAL original
replace_certificate to raw memory substitution. Variable images contribute
their cores: the source's type payload supplies the output variable's type.
Renaming and binder lifting commute exactly.

`CertificateBetaMemory` proves the actual substitution_certificate is tracked
by memory substitution and that literal dependent beta has a memory descendant
pruning that output. General beta_packet also converts the argument to the
lambda annotation and retains that classifier proof; this extra metadata is
not covered by the literal-beta theorem.

`TypingMemoryCarrier` includes the target-context decoration with substituted
auxiliary typing memory. This corrects the empty-source-environment issue:
there need be no substitution image from which to bound the target context.
Root readbacks are bounded, but full auxiliary output simulation is open.

The next experiment retains binder annotation memories at their variable
occurrences so existing memory substitution propagates them automatically.
Its closure under general beta, binder change and classifier extraction must
be proved, not inferred from native normalization. See [continuation](support/NEXT.md).

The original source, PTS, checker/producer, A/C/J and note/PDF are unchanged.
Fresh verification is recorded in [CHECKS.md](CHECKS.md).
