# Original-source grade and readback bounds

Step 2 remains open. Ten new modules leave all 2,613 preceding proof files,
the original source/checker/producer, PTS and A/C/J unchanged.

## Proved construction

- `NormalizedSyntaxBounds` bounds classifier grades using raw syntax and
  normalized-context lookup grades. It does not use expanded proof height.
- `NormalizedGradeSupport` and `NormalizedRawGradeSupport` cover every stored
  auxiliary typing/classifier subtree. Normal terms use neutral-spine bounds;
  raw terms have grade support R + nodes(t). Supported data also bound their
  literal ranks. Arbitrary weak-script payload sizes are not bounded.
- `NormalizedPacketBounds` derives normalized-context grades from the RAW
  context mass. `NormalizedBinaryInitialization` constructs packets after
  original rank compression and proves support at most 2L, with L the original
  binary source length. `NormalizedFixedProducer` supplies a syntax-directed
  auxiliary worker using original strong application at that fixed stage. Its
  output agrees with original accepted certificates; it does not replace the
  six-rule producer or its typing checker.
- `NormalizedNativeProfile` compares auxiliary typing to the ORIGINAL PTS,
  derives original RankSafe from supported data, and uses the existing
  quantitative memory argument. Every original reduction chain from t has
  length and reduct nodes bounded by tower(R+1,2*nodes(t)+2). These are native
  comparison results, not EA deductions.
- `NormalizedReadbackResources` derives expansion fuel and complete pullback
  list bounds. `NormalizedSourceProfile` bounds actual source-root normal
  types and normalized contexts. The context mass is at most n*(H+1), where
  H = tower(2L+1,2L+2). Actual strong normalization certificate codes are at
  most 8^(3*((H+1)^2+H)+2).
- `SourceReadbackWitnesses.source_comparison` constructs both strong readbacks,
  common reduct programs and full executable pullback lists for source
  equality. Its compressed/binary corollaries refer to the ORIGINAL input.
  List codes and counters are bounded by
  tower(3L+58,4*(L+1)^2+24). These and the strong certificate codes are at most
  tower(8*(L+1)^3+100,2), with supplied-tower and fixed-small-input corollaries.

## Still required for step 2

Source root fields and all auxiliary grades are bounded. This does not yet
bound every internal field or the complete construction of auxiliary data,
nor full trace checking (normal steps, term equality, decoding). A bounded
proof-DAG/finite-closure construction still needs an actual field-provenance
bound and serialization/pruning proof; it is not supplied by a finite-universe
conditional alone. Weak readback ignores discarded fields, which must be
replaced or erased before bounding arbitrary witness payloads.

Actual `ElementaryArithmetic.derives []` deductions of bounded soundness and
literal C^(2S), fully relativizing all trace variables, remain absent. Native
correctness and the supplied-tower inequalities cannot stand in for them.
[Exact verification](CHECKS.md); [next construction](support/NEXT.md).
