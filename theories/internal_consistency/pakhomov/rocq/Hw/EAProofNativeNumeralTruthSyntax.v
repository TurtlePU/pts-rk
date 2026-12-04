(** The exact bounded transfer formula used to synchronize numeral syntax
    with ordinal values.  The code and value guards are implications: a
    trace may contain values outside the final table until their bounds are
    inherited from the requested endpoint. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EANativeFieldSemantics EANativeRelationTrace EAProofSyntaxH EAProofSyntaxHGuards
  EAProofNativeSyntaxTyping EACodedSatisfactionAssignmentsSyntax EACodedSatisfactionAssignments
  EACodedSatisfactionRowsSyntax EACodedSatisfactionAccess.
Import ListNotations.
Unset Implicit Arguments.

Definition eann_at_ordinal_formula D slots stride truths code ordinal := bounded_forall stride
  (Imp (Not (le (ren_term S stride) (Var 0)))
    (Imp (ecs_assignment_formula (Var 0) (ren_term S D) (ren_term S slots))
      (Imp (field_formula (Var 0) (ren_term S D) zero (ren_term S ordinal))
        (ecs_truth_formula (ren_term S truths) (ren_term S stride) (ren_term S code) (Var 0))))).
Definition eann_numeral_truth_formula cap D slots stride truths code ordinal :=
  And (eap_h_diagram_formula false code)
    (Imp (le code cap) (Imp (Not (le D ordinal))
      (eann_at_ordinal_formula D slots stride truths code ordinal))).
Definition eann_numeral_truth_template :=
  eann_numeral_truth_formula (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (Var 1) (Var 0).

Theorem eann_numeral_truth_delta0 : delta0b TEA eann_numeral_truth_template = true.
Proof.
  apply delta0b_correct. split.
  - unfold eann_numeral_truth_template, eann_numeral_truth_formula.
    change (formula_wf TEA (eap_h_diagram_formula false (Var 1)) &&
      formula_wf TEA (Imp (le (Var 1) (Var 2)) (Imp (Not (le (Var 3) (Var 0)))
        (eann_at_ordinal_formula (Var 3) (Var 4) (Var 5) (Var 6) (Var 1) (Var 0)))) = true).
    rewrite eap_h_diagram_language by reflexivity. reflexivity.
  - apply arithmetic_bounded_and; [apply eap_h_diagram_bounded|].
    apply B_Imp; [apply B_Rel2|]. apply B_Imp; [apply B_Not, B_Rel2|].
    apply boundedb_sound. reflexivity.
Qed.
Theorem eann_numeral_truth_scoped : scoped 7 eann_numeral_truth_template = true.
Proof.
  unfold eann_numeral_truth_template, eann_numeral_truth_formula.
  change (scoped 7 (eap_h_diagram_formula false (Var 1)) &&
    scoped 7 (Imp (le (Var 1) (Var 2)) (Imp (Not (le (Var 3) (Var 0)))
      (eann_at_ordinal_formula (Var 3) (Var 4) (Var 5) (Var 6) (Var 1) (Var 0)))) = true).
  rewrite eap_h_diagram_scoped by reflexivity. reflexivity.
Qed.

Definition eann_at_ordinal M D slots stride truths z code ordinal := forall assignment,
  ~er_order M stride assignment -> ecs_assignment M assignment D slots ->
  ean_field M assignment D z ordinal -> ecs_truth M truths stride code assignment.
Definition eann_numeral_truth M cap D slots stride truths z code ordinal :=
  eas_h_typed M false code /\ (er_order M code cap -> ~er_order M D ordinal ->
    eann_at_ordinal M D slots stride truths z code ordinal).

Section TruthSyntax.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eann_at_ordinal_denote rho tD tsl ts tt tc to D slots stride truths code ordinal z :
  er_term_denote M rho tD D -> er_term_denote M rho tsl slots -> er_term_denote M rho ts stride ->
  er_term_denote M rho tt truths -> er_term_denote M rho tc code -> er_term_denote M rho to ordinal ->
  er_zero M z ->
  (er_formula_denote M rho (eann_at_ordinal_formula tD tsl ts tt tc to) <->
   eann_at_ordinal M D slots stride truths z code ordinal).
Proof.
  intros HD Hslots Hstride Htruths Hcode Hordinal Hz. unfold eann_at_ordinal_formula.
  rewrite (enc_bounded_forall_denote M A rho ts _ stride Hstride).
  assert (E : forall a, er_formula_denote M (er_extend M a rho)
      (Imp (Not (le (ren_term S ts) (Var 0)))
        (Imp (ecs_assignment_formula (Var 0) (ren_term S tD) (ren_term S tsl))
          (Imp (field_formula (Var 0) (ren_term S tD) zero (ren_term S to))
            (ecs_truth_formula (ren_term S tt) (ren_term S ts) (ren_term S tc) (Var 0))))) <->
      (~er_order M stride a -> ecs_assignment M a D slots ->
        ean_field M a D z ordinal -> ecs_truth M truths stride code a)).
  { intro a. change (((~er_formula_denote M (er_extend M a rho) (le (ren_term S ts) (Var 0))) ->
      er_formula_denote M (er_extend M a rho) (ecs_assignment_formula (Var 0) (ren_term S tD) (ren_term S tsl)) ->
      er_formula_denote M (er_extend M a rho) (field_formula (Var 0) (ren_term S tD) zero (ren_term S to)) ->
      er_formula_denote M (er_extend M a rho) (ecs_truth_formula (ren_term S tt) (ren_term S ts) (ren_term S tc) (Var 0))) <->
      (~er_order M stride a -> ecs_assignment M a D slots -> ean_field M a D z ordinal -> ecs_truth M truths stride code a)).
    rewrite (er_le_values M A (er_extend M a rho) (ren_term S ts) (Var 0) stride a ltac:(enc_eval A) ltac:(enc_eval A)),
      (ecs_assignment_denote M classic HM (er_extend M a rho) (Var 0) (ren_term S tD) (ren_term S tsl)
        a D slots ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
      (ean_field_denote M classic A (er_extend M a rho) (Var 0) (ren_term S tD) zero (ren_term S to)
        a D z ordinal ltac:(enc_eval A) ltac:(enc_eval A) Hz ltac:(enc_eval A)),
      (ecs_truth_denote M classic HM (er_extend M a rho) (ren_term S tt) (ren_term S ts) (ren_term S tc) (Var 0)
        truths stride code a ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
  setoid_rewrite E. unfold eann_at_ordinal. split.
  - intros H a Ha. exact (H a (ecs_strict_weak M classic HM a stride Ha) Ha).
  - intros H a _ Ha. exact (H a Ha).
Qed.

Theorem eann_numeral_truth_denote cap D slots stride truths z code ordinal : er_zero M z ->
  (enrt_relation M (enc_values M [cap;D;slots;stride;truths]) eann_numeral_truth_template code ordinal <->
   eann_numeral_truth M cap D slots stride truths z code ordinal).
Proof.
  intro Hz. pose (rho := er_extend M ordinal (er_extend M code (enc_values M [cap;D;slots;stride;truths]))).
  change (er_formula_denote M rho (eann_numeral_truth_formula (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (Var 1) (Var 0)) <->
    eann_numeral_truth M cap D slots stride truths z code ordinal).
  unfold eann_numeral_truth_formula, eann_numeral_truth. rewrite (er_and_denote M classic),
    (eas_h_typed_denote M classic HM rho false (Var 1) code ltac:(enc_eval A)).
  change ((eas_h_typed M false code /\
    (er_formula_denote M rho (le (Var 1) (Var 2)) -> ~er_formula_denote M rho (le (Var 3) (Var 0)) ->
      er_formula_denote M rho (eann_at_ordinal_formula (Var 3) (Var 4) (Var 5) (Var 6) (Var 1) (Var 0)))) <->
    (eas_h_typed M false code /\ (er_order M code cap -> ~er_order M D ordinal ->
      eann_at_ordinal M D slots stride truths z code ordinal))).
  rewrite (er_le_values M A rho (Var 1) (Var 2) code cap ltac:(enc_eval A) ltac:(enc_eval A)),
    (er_le_values M A rho (Var 3) (Var 0) D ordinal ltac:(enc_eval A) ltac:(enc_eval A)),
    (eann_at_ordinal_denote rho (Var 3) (Var 4) (Var 5) (Var 6) (Var 1) (Var 0) D slots stride truths code ordinal z
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) Hz).
  reflexivity.
Qed.

End TruthSyntax.
Print Assumptions eann_numeral_truth_delta0.
Print Assumptions eann_numeral_truth_scoped.
Print Assumptions eann_numeral_truth_denote.
