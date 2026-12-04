(** Measured regularity at any actual occurrence of the original source.
    Both changed-binder clauses are discharged by their physical rule. *)
From ManuscriptWholeSourceWalk Require Walk Occurrence.
From ManuscriptMeasuredProductRule Require Endpoint.
From ManuscriptLambdaFinish Require Endpoint.
From ManuscriptWholeRoot Require Caller Readback Writer.
From ManuscriptFormationOffer Require Measured.
From ManuscriptFormationJoin Require TraceEndpoint.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptMeasuredBottom Require Tagged.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmetic.ElementaryArithmetic.
Definition source := Walk.run ManuscriptMeasuredProductRule.Endpoint.at_rule ManuscriptLambdaFinish.Endpoint.lambda.
Definition tagged := Occurrence.tagged ManuscriptMeasuredProductRule.Endpoint.at_rule ManuscriptLambdaFinish.Endpoint.lambda.
Theorem bottom G e tags (entry:derives G(TraceEntry.entry e))
 (fixed:derives G(Tagged.pair e tags)):derives G(Measured.result(Readback.target e tags)).
Proof. exact(Caller.root_formation ManuscriptMeasuredProductRule.Endpoint.at_rule ManuscriptLambdaFinish.Endpoint.lambda G e tags entry fixed). Qed.
Theorem elaborate (write:Writer.at_occurrence):TraceEndpoint.elaborates.
Proof. exact(Caller.from_rules ManuscriptMeasuredProductRule.Endpoint.at_rule ManuscriptLambdaFinish.Endpoint.lambda write). Qed.
Print Assumptions source.
Print Assumptions tagged.
Print Assumptions bottom.
Print Assumptions elaborate.
