(** Native bounded definability of the actual coded claim-validity predicate. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas EARelationalSemantics EARelationalModelLaws
  EANativeInduction EANativeCodingSyntax EANativeEvalTactics EAProofSyntaxH
  EAProofNativeSyntaxTyping EACodedSatisfactionAssignmentsSyntax EACodedSatisfactionAssignments
  EACodedSatisfactionAccess EACodedSatisfactionLocality EACodedSatisfactionRowsSyntax
  EACodedSatisfactionValiditySyntax.
Import ListNotations.
Unset Implicit Arguments.

Definition ecs_all_assignments M D slots stride truths code := forall assignment,
  ~er_order M stride assignment -> ecs_assignment M assignment D slots -> ecs_truth M truths stride code assignment.
Definition ecs_validity M cap D slots stride truths code := er_order M code cap /\
  eas_h_typed M false code /\ ecs_all_assignments M D slots stride truths code.

Section Validity.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Local Opaque ecs_assignment_formula ecs_truth_formula eap_h_formula_graph.

Theorem ecs_all_assignments_denote rho tD tsl ts tt tc D slots stride truths code :
  er_term_denote M rho tD D -> er_term_denote M rho tsl slots -> er_term_denote M rho ts stride ->
  er_term_denote M rho tt truths -> er_term_denote M rho tc code ->
  (er_formula_denote M rho (ecs_all_assignments_formula tD tsl ts tt tc) <->
   ecs_all_assignments M D slots stride truths code).
Proof.
  intros HD Hslots Hstride Htruths Hcode. unfold ecs_all_assignments_formula.
  rewrite (enc_bounded_forall_denote M A rho ts _ stride Hstride).
  assert (E : forall a, er_formula_denote M (er_extend M a rho)
    (Imp (And (Not (le (ren_term S ts) (Var 0)))
      (ecs_assignment_formula (Var 0) (ren_term S tD) (ren_term S tsl)))
      (ecs_truth_formula (ren_term S tt) (ren_term S ts) (ren_term S tc) (Var 0))) <->
    (~er_order M stride a -> ecs_assignment M a D slots -> ecs_truth M truths stride code a)).
  { intro a.
    change ((er_formula_denote M (er_extend M a rho)
      (And (Not (le (ren_term S ts) (Var 0))) (ecs_assignment_formula (Var 0) (ren_term S tD) (ren_term S tsl))) ->
      er_formula_denote M (er_extend M a rho)
        (ecs_truth_formula (ren_term S tt) (ren_term S ts) (ren_term S tc) (Var 0))) <->
      (~er_order M stride a -> ecs_assignment M a D slots -> ecs_truth M truths stride code a)).
    rewrite (er_and_denote M classic),
      (ecs_assignment_denote M classic HM (er_extend M a rho) (Var 0) (ren_term S tD) (ren_term S tsl)
        a D slots ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
      (ecs_truth_denote M classic HM (er_extend M a rho) (ren_term S tt) (ren_term S ts) (ren_term S tc) (Var 0)
        truths stride code a ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
    change (((~er_formula_denote M (er_extend M a rho) (le (ren_term S ts) (Var 0))) /\
      ecs_assignment M a D slots -> ecs_truth M truths stride code a) <->
      (~er_order M stride a -> ecs_assignment M a D slots -> ecs_truth M truths stride code a)).
    rewrite (er_le_values M A (er_extend M a rho) (ren_term S ts) (Var 0) stride a ltac:(enc_eval A) ltac:(enc_eval A)).
    tauto. }
  setoid_rewrite E. unfold ecs_all_assignments. split.
  - intros H a Ha Hassignment. exact (H a (ecs_strict_weak M classic HM a stride Ha) Ha Hassignment).
  - intros H a _ Ha Hassignment. exact (H a Ha Hassignment).
Qed.

Theorem ecs_validity_denote rho tcap tD tsl ts tt tc cap D slots stride truths code :
  er_term_denote M rho tcap cap -> er_term_denote M rho tD D -> er_term_denote M rho tsl slots ->
  er_term_denote M rho ts stride -> er_term_denote M rho tt truths -> er_term_denote M rho tc code ->
  (er_formula_denote M rho (ecs_validity_formula tcap tD tsl ts tt tc) <->
   ecs_validity M cap D slots stride truths code).
Proof.
  intros Hcap HD Hslots Hstride Htruths Hcode. unfold ecs_validity_formula, ecs_validity.
  rewrite !(er_and_denote M classic), (er_le_values M A rho tc tcap code cap Hcode Hcap),
    (eas_h_typed_denote M classic HM rho false tc code Hcode),
    (ecs_all_assignments_denote rho tD tsl ts tt tc D slots stride truths code HD Hslots Hstride Htruths Hcode).
  reflexivity.
Qed.

Theorem ecs_validity_bounded_definable cap D slots stride truths :
  ean_bounded_definable M (ecs_validity M cap D slots stride truths).
Proof.
  exists ecs_validity_template, (enc_values M [cap;D;slots;stride;truths]).
  split; [exact ecs_validity_delta0|]. intro code. unfold ecs_validity_template.
  apply ecs_validity_denote; enc_eval A.
Qed.

End Validity.

Print Assumptions ecs_all_assignments_denote.
Print Assumptions ecs_validity_denote.
Print Assumptions ecs_validity_bounded_definable.
