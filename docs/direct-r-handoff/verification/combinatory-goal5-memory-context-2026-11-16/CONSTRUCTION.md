# Declaration completion and general beta tracking

**Step 2 remains open.** These results track the full beta packet, initialize
declaration-completed memory in original source length, and establish a
restricted sharing relation. They do not prove full transport composition or
the actual EA bounded-soundness/C^(2S) deductions.

`MemoryContextCompletion.complete` retains the current declaration memory at
each variable occurrence. A binder supplies its complete annotation as the
fresh declaration. Existing memory substitution therefore retains annotation
metadata with a substituted argument; no reduction rule is added.
Original annotated erasure is unchanged. `MemoryContextSafety.safe` preserves
the original native grade allowance from actual typed declaration memories.
`MemoryContextBounds.size` bounds size by (E+1)*3^N, where N is input memory
size and E bounds initial environment entries. Binder nesting contributes
multiplicative syntax factors, not a growing tower height.

`MemoryContextSubstitution` proves compatibility with renaming and pruning,
and the replacement theorem whose source declaration payload supplies image
metadata. Its image condition survives actual binder lifting.
`CertificateConvertedBetaMemory.converted_substitution` instantiates this for
the original converted argument. `beta_tracked` then covers the ACTUAL
`beta_packet`, including both conversions and the retained final classifier,
by a descendant of the explicit input carrier. Relating that carrier to all
reachable producer states remains an obligation.

`CompletedMemoryInitialization` completes the ACTUAL closed binary compiler's
typing memory. It still normalizes in L+4 rounds. Every descendant is bounded
by tower(6L+63,2), with supplied-tower and fixed-small-input corollaries. This
does not yet initialize an invariant for the ready-cache compiler.

`MemoryFieldCoverage` permits pruning, reassociation, reordering and duplication
of existing Keep payloads. It preserves erasure and maximum term-field size,
and commutes with renaming, substitution, application, passes and rounds.
Arbitrary duplication of an active term as its own garbage was excluded:
application can consume the active function while its copy survives.
The retained rule duplicates a payload that both sides already retain.

This relation does not yet handle all mixed reduction/sharing histories. In
binder transport, one copy can become a new declaration while another retains
the old declaration. `rounds_fields` alone does not bound such raw outputs.

Before further sharing machinery, the next pilot separates certificate typing
structure from equality-code interiors in the ACTUAL cached transport. A
uniform power recurrence with a source-derived bound on current term size
could avoid the old span-height recurrence. Fixed literal-grade normalization
would bound comparison witnesses separately. This is a proposed experiment,
not an established replacement of the remaining contract.
[Continuation and exact limits](support/NEXT.md).

The original checker/producer, source, PTS, A/C/J and note/PDF are unchanged.
Fresh verification is recorded in [CHECKS.md](CHECKS.md).
