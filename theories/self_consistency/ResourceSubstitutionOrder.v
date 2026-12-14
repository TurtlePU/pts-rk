(** A boundary for generalizing the fixed native frames: this beta instance
    preserves multiplicity but changes the literal order of free
    resource occurrences. This is an external counterexample, not a native
    exchange operation or an obstruction to a provenance-sensitive driver. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Reduction.
From PTSrk.SelfConsistency Require Import ResourceTypingAnalysis ResourceAnalysisBeta.
Import ListNotations.
Module ResourceSubstitutionOrder.
Import ResourceTyping.ResourceTyping ResourceTypingExpression.ResourceTypingExpression
 ResourceTypingAnalysis.ResourceTypingAnalysis CheckerComparisons.CheckerComparisons.

Definition one x := rcons x rnil.
Definition function_type A B := arrow(one A)B.
Definition body : Term nat 3 := app(var fzero)(var(fsucc fzero)).
Definition argument : Term nat 2 := var(fsucc fzero).
Definition source : Term nat 2 := app(lam(𝓤 0)body)argument.
Definition target : Term nat 2 := app argument(var fzero).
Definition output_proof A B := rapp(rvar(function_type A B))(one(rvar A)).
Definition input_proof A B := rapp(rabs(output_proof A B))(one(rvar(function_type A B))).
Definition source_context A B := [(0,A);(1,function_type A B)].
Definition target_context A B := [(1,function_type A B);(0,A)].
Definition target_expression A B := Both(type_expression(function_type A B))(reflexive_argument A).
Definition source_expression A B := Both(target_expression A B)(reflexive_argument(function_type A B)).

Theorem original_beta : source →ᵝ target.
Proof. change(source →ᵝ subst body argument);apply step_beta. Qed.

Theorem source_analysis selected A B :
 Analysis selected 2 source(input_proof A B)(source_context A B)B(source_expression A B).
Proof. apply analysis_exact;reflexivity. Qed.

Theorem target_analysis selected A B :
 Analysis selected 2 target(output_proof A B)(target_context A B)B(target_expression A B).
Proof. apply analysis_exact;reflexivity. Qed.

Theorem contexts_distinct A B : source_context A B <> target_context A B.
Proof. discriminate. Qed.

Theorem contexts_permuted A B : Permutation(source_context A B)(target_context A B).
Proof. apply perm_swap. Qed.

Theorem no_same_context_target selected A B T e :
 ~Analysis selected 2 target(output_proof A B)(source_context A B)T e.
Proof.
 intro H;apply analysis_exact in H.
 pose proof(proj1(analysis_exact _ _ _ _ _ _ _)(target_analysis selected A B))as K.
 rewrite K in H;discriminate.
Qed.

(** The mismatch occurs with accepted candidates, not merely malformed types. *)
Theorem accepted_source selected :
 infer selected source(input_proof ground ground)=Some(source_context ground ground,ground).
Proof. reflexivity. Qed.
Theorem accepted_target selected :
 infer selected target(output_proof ground ground)=Some(target_context ground ground,ground).
Proof. reflexivity. Qed.
End ResourceSubstitutionOrder.
Print Assumptions ResourceSubstitutionOrder.original_beta.
Print Assumptions ResourceSubstitutionOrder.source_analysis.
Print Assumptions ResourceSubstitutionOrder.target_analysis.
Print Assumptions ResourceSubstitutionOrder.contexts_distinct.
Print Assumptions ResourceSubstitutionOrder.contexts_permuted.
Print Assumptions ResourceSubstitutionOrder.no_same_context_target.
Print Assumptions ResourceSubstitutionOrder.accepted_source.
Print Assumptions ResourceSubstitutionOrder.accepted_target.
