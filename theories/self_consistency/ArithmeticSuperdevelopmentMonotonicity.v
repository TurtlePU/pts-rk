(** Two scoped triangles rigorously commute one greedy observation with one
    optional edge. The second input scope is recovered from the first edge. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticModelCarrier ArithmeticWorkerBodyParallelProgram ArithmeticParallelPassObservation ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentScopedTriangle ArithmeticSuperdevelopmentTriangleSyntax.
Module ArithmeticSuperdevelopmentMonotonicity.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentScopedTriangle.ArithmeticSuperdevelopmentScopedTriangle.
Local Abbreviation ob:=ArithmeticParallelPassObservation.obs.
Local Abbreviation edge:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation greedy:=ArithmeticSuperdevelopmentTriangleSyntax.greedy.
Theorem commute G p q n t u F U (A:resources G p) (B:resources G q)
 (H:q 0=p 4) (D:q 1=p 5) (N:derives G (Le (p 14) (q 14))) (S:derives G (sc p n t))
 (L:derives G (edge (p 0) (p 1) n t u)) (F0:derives G (ob (greedy p) n t F)) (U0:derives G (ob (greedy q) n u U)):
 derives G (edge (q 4) (q 5) n F U).
Proof.
 eapply (triangle_edge G q n u F U);[exact B| | |exact U0].
 - eapply ArithmeticModelCarrier.original_fact;[exact N|exact (scope_model _ _ A)|exact (scope_model _ _ B)|exact (image G p n t u A L S)].
 - unfold ArithmeticSuperdevelopmentSubstitutionInduction.observed;rewrite H,D;exact (triangle_edge G p n t u F A S L F0).
Qed.
End ArithmeticSuperdevelopmentMonotonicity.
Print Assumptions ArithmeticSuperdevelopmentMonotonicity.commute.
