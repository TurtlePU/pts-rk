# Continue step 2 — no completion at this checkpoint

The accepted group fixes the auxiliary grade height from original raw source
syntax. The exact EA bounded-soundness and fully relativized C^(2S) deductions
are still absent. Preserve the original source, six-rule producer/checker,
PTS and A/C/J; auxiliary normalization is not original typing acceptance.

1. Instrument full StandardPullbackTrace.check_trace. Reuse execute_costed,
   add exact original normal_step costs including Runtime.substCosted, literal
   term equality and program/list decoding. Bound all intermediate inputs via
   normal-path length and StandardWitnessBounds.walk_encoding. A fixed
   expression bound in list length/counters/initial encoding suffices; do not
   place a tower-sized intermediate into the height of a new tower.
2. Bound auxiliary internal fields and construct bounded proof-DAG/closure
   data if that is the chosen EA invariant. Source root fields and all stored
   grades are now bounded, but the internal fields created by hereditary/raw
   substitution have no complete original-L size/provenance theorem. Prove
   which raw substituted input fields reduce to each output field. Also remove
   irrelevant weak-script payloads before using a finite proof universe:
   weak readN ignores discarded fields, so arbitrary weak scripts need not be
   small even when their expansion count is bounded. ReadbackScriptBounds
   supplies bounded replacement scripts, not a bound on arbitrary junk.
3. Construct actual ElementaryArithmetic.derives [] data covering all sixteen
   rules, transport/worker clauses and Bottom separation, first under an
   explicit supplied tower and then for literal C^(2S), fully relativizing all
   trace variables. Native correctness and the finite-search proposal do not
   discharge these obligations.

No general infeasibility theorem or task blocker has been proved. The
field-provenance/DAG route is a proposal, not a newly established theorem.
First read: sed -n '55,110p' theories/Interpretation_of_R/DirectREval.v
