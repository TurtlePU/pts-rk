# Bounded executable equality replacement

Step 2 remains open. Six modules replace native equality-witness selection
with an actual costed operation, without changing the original source, checker,
producer, PTS, or consistency formula.

- `NormalOrderEqualityStep` scans the original annotated normal-order strategy,
  constructs its actual StepCode and computes the target using instrumented
  annotated substitution. Scan work is exactly the input node count.
- `NormalOrderEqualityTrace` runs that operation and assembles original equality
  codes. Success is sound without any typing or profile premise. A supplied
  reduction profile bounds termination, witness mass, literal ranks and work.
- `NormalOrderEqualityComparison` normalizes both endpoints, compares the
  actual outputs, and constructs their equality witness. Native equivalence
  and profiles prove success; the old confluence witness is not executed.
- `CertificateEqualityExecution` recursively retains every original typing
  field and replaces conversion equalities by this comparison. Its success
  theorem preserves the original same_typing relation. Explicit per-conversion
  requirements imply success and a complete work bound.
- `CertificateEqualityProfiles` derives all those requirements from original
  native checked certificates, well-formed contexts and valid classifier
  environments. The output is checked and has identical literal producer output.
- `BinaryEqualityExecution` bounds actual replacement work and the complete
  output tree code by `tower(8*(L+1)^3+400,2)`, including supplied-tower and
  fixed-small-input corollaries. Its reduct theorem attaches this operation to
  the preceding native root-reduct witnesses.

The requirements are proved from source data, not added as admission conditions.
However, the reduct theorem does not cost selecting or constructing its input
typing structure. Fusing the new recoder with transport and covering all
producer queries remain obligations.

There is a further internalization boundary: `CertificateNativeSafety` uses
native `type_rank_unique`, and the endpoint profiles inherit that dependency.
They therefore cannot establish the same internal coherence circularly. An
independently bounded coherence proof or a separately proved annotated
operational invariant must precede their use inside EA. This is a dependency
gap, not a proof that the internal-consistency target is infeasible.

The exit remains actual `ElementaryArithmetic.derives []` data for bounded
soundness and the literal fully relativized C^(2S). No such deduction is
claimed here. [Verification](CHECKS.md) records fresh closure and recursive VM
acceptance, exact pristine assumptions, preserved sources and all feedback.
