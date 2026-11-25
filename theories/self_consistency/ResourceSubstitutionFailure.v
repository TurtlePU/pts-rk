(** A second general-substitution boundary: a rejected positive source
    analysis can become structural failure after beta substitution. A uniform
    all-candidate driver therefore cannot always return a positive target graph. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import ResourceSubstitutionOrder.
Import ListNotations.
Module ResourceSubstitutionFailure.
Import ResourceTyping.ResourceTyping ResourceTypingExpression.ResourceTypingExpression
 ResourceTypingAnalysis.ResourceTypingAnalysis CheckerComparisons.CheckerComparisons.
Import ResourceSubstitutionOrder.ResourceSubstitutionOrder.

Definition input := rapp(rabs(output_proof ground ground))(one(rvar ground)).
Definition output := rapp(rvar ground)(one(rvar ground)).
Definition context := [(0,ground);(1,ground)].
Definition expression := Both(target_expression ground ground)
 (Both(Both(type_expression ground)(Compare ground(function_type ground ground)))(Truth true)).

Theorem source_analysis selected : Analysis selected 2 source input context ground expression.
Proof. apply analysis_exact;reflexivity. Qed.
Theorem source_residual_false : eval expression=false.
Proof. reflexivity. Qed.
Theorem target_structural_failure selected : analyse selected target output=None.
Proof. reflexivity. Qed.
Theorem no_target_analysis selected G A e : ~Analysis selected 2 target output G A e.
Proof. intro H;apply analysis_exact in H;discriminate. Qed.
Theorem both_checker_reject selected : infer selected source input=None /\ infer selected target output=None.
Proof. split;reflexivity. Qed.
End ResourceSubstitutionFailure.
Print Assumptions ResourceSubstitutionFailure.source_analysis.
Print Assumptions ResourceSubstitutionFailure.source_residual_false.
Print Assumptions ResourceSubstitutionFailure.target_structural_failure.
Print Assumptions ResourceSubstitutionFailure.no_target_analysis.
Print Assumptions ResourceSubstitutionFailure.both_checker_reject.
