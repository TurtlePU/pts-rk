# Identity-grammar low-validity pilot

Final incremental check `feedback/run.YgBsOp` passed (exit 0, 71 seconds,
06:55:34–06:56:45 UTC, 30 October 2026; result retrieved). Fourteen explicit
assumption reports are closed. Only the inherited Interpretation_of_R and
SelfConsistency logical-loadpath warnings occur. This record is incremental;
combined fresh/kernel/pristine acceptance belongs to `../acceptance/`.

Final source: `theories/self_consistency/ResourceBetaIdentityPilot.v`,
SHA256 `8fe20f6cf159239dc041264b0473d511aebc36664d49fccb6324581d4eff42e5`.
The compiler-generated dependency cone contains 22 project sources, all equal
to the compiled source copies. `manifest.json` records these and the bytecode
hashes. No old proof source was edited by this worker. Root registered the new
Dune entry; the separate rank pilot is owned and archived by its worker.

## What is checked

The actual original-PTS terms use the existing 29-tag/pair carrier `C:U2`.
The Boolean checker follows the left branch and accepts exactly a final NZero
leaf. `Valid(d)` is its literal Boolean observation at `U1` (lines 25–36).
The source interpretation is a new, deliberately restricted grammar:

- `subject(Atom t) = U(tag_number t)`;
- `subject(Pair d a) = (lambda _:subject(a).0) subject(d)`.

Thus every pair records an exact original annotated identity-root beta step.
Its right field is annotation data, not a second resource premise. Actual
forward/inverse validity terms have types at U3 (lines 38–55). They quantify
arbitrary original-typed carrier inputs, not only quoted trees.

The actual iterator replaces every leaf of a raw driver by a seed. Both
forward and inverse validity transport use independent Gen4 of the driver and
have full types at U7 (lines 58–103). No acceptance of the driver is required.
Generation of the result is constructed in the SAME Gen4 representation
(lines 105–133). The output predicate is opened first, so the motive is
`P(Iter c d):U4`, not `Gen4(Iter c d):U6`.

A genuine eta issue is handled by a second structural fold on the seed.
`Iter(Atom t,d)` is an eta expansion of arbitrary d; it is not assumed
beta-equal to d. The repeated seed proof is shared by an ordinary lambda and
application. No eta rule, let primitive, or Church-function extensionality is
used. `composition_typed` composes two transports at U7. `reentry_typed`
(lines 149–161) feeds the actual constructed generation of `Iter c d` back
into the iterator as its DRIVER evidence. No successor generation premise
is supplied.

`checker_quote_beta` (line 206) and `iterate_quote_beta` (line 249) connect
these actual programs to the native data functions. `filled_subject_forward`
(line 258) supplies an original raw forward beta path for every driver/seed.
All raw inputs are generated, including rejected constant leaves. The data
size bound is `size(fill c d) <= size(c)*size(d)`; this is not a bound on the
whole reduced PTS evidence term.

`accepted_resource` (line 280) proves exact agreement with the independently
defined constant/identity-wrapper judgment `IdentityResource`. This restricted
judgment has no multiset environment or general application/lambda rules.
`not_two_premise_checker` (line 291) explicitly refutes interpreting the
left-projection checker as validating both fields: a good left leaf paired
with a bad right leaf still passes.

## Limits and next obligation

This passes a concrete shared-carrier, fixed-validity, generation-replenishment
and re-entry test. It is NOT the proposed non-idempotent resource certificate
checker, dependent application, general forward/inverse substitution, arbitrary
conversion transport, source soundness, all-budget rejection, or consistency.
Generation replenishment works here because the transformation is structurally
homomorphic. The identity checker avoids branching and provenance challenges.
See `NEXT.md` for the next actual duplication/erasure gate.

## Feedback retained

- `run.Yo9bsk`: exit 1 /75s; invalid eta shortcut in generation replenishment.
- `run.6intHc`: exit 1 /169s; all term typings passed, then local named Pair
  shadowed the raw constructor.
- Isolated `time02.log`: exit 1 at that same name collision. Before sharing,
  generation typing took 77.095s in the reflected check and 77.862s at Qed.
  The exact source is `source02` in the manifest. Separate launch/completion
  timestamps were not recorded for this isolated diagnostic.
- `run.JHHXBr`: exit 1 /23s; after actual sharing, a missing space around beta
  notation caused a lexer error in the added correspondence statement.
- `run.G4voTb`: exit 1 /47s; correspondence passed up to an unavailable arrow
  notation, replaced by the existing explicit `reduces_to nat 0` predicate.
- `run.tYHsdI`: exit 0 /57s; complete first candidate, 12 closed reports.
- `run.YgBsOp`: exit 0 /71s; final re-entry and counterexample added, 14 closed.

All six feedback commands, starts, ends, exits and logs are retained. Each
owned source version is stored once under its content hash. The unchanged
incremental driver and the small correspondence/archive scripts are retained.
