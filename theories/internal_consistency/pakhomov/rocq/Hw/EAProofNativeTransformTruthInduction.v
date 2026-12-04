(** Explicit Delta0 truth-agreement witnesses for native transformations.
    The supplied assignment relation has right, left and depth in slots 0--2. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EAProofSyntaxH EAProofSyntaxHGuards EAProofNativeSyntaxTyping
  EACodedSatisfactionAssignmentsSyntax EACodedSatisfactionAssignments
  EACodedSatisfactionRowsSyntax EACodedSatisfactionAccess.
Import ListNotations.
Unset Implicit Arguments.

Definition eanf_truth_relation_slots i := match i with
  | 0 => 0 | 1 => 1 | 2 => 4 | S (S (S j)) => 10+j end.
Definition eanf_truth_body q :=
  Imp (Not (le (Var 8) (Var 1))) (Imp (Not (le (Var 8) (Var 0)))
    (Imp (ecs_assignment_formula (Var 1) (Var 6) (Var 7))
      (Imp (ecs_assignment_formula (Var 0) (Var 6) (Var 7))
        (Imp (ren eanf_truth_relation_slots q)
          (Iff (ecs_truth_formula (Var 9) (Var 8) (Var 3) (Var 1))
            (ecs_truth_formula (Var 9) (Var 8) (Var 2) (Var 0))))))).
Definition eanf_truth_formula q := And (eap_h_formula_graph (Var 0))
  (Imp (le (Var 1) (Var 3)) (Imp (le (Var 0) (Var 3))
    (bounded_forall (Var 6) (bounded_forall (Var 7) (eanf_truth_body q))))).
Definition eanf_truth_agreement M cap D slots stride truths
    (E : er_carrier M -> er_carrier M -> er_carrier M -> Prop) depth x y :=
  eas_h_typed M false y /\ (er_order M x cap -> er_order M y cap ->
    forall a b, er_order M a stride -> er_order M b stride ->
      ~er_order M stride a -> ~er_order M stride b ->
      ecs_assignment M a D slots -> ecs_assignment M b D slots -> E depth a b ->
      (ecs_truth M truths stride x a <-> ecs_truth M truths stride y b)).
Definition eanf_truth_env M cap D slots stride truths rho :=
  er_extend M cap (er_extend M D (er_extend M slots (er_extend M stride (er_extend M truths rho)))).

Lemma eanf_truth_delta0 q : delta0b TEA q = true -> delta0b TEA (eanf_truth_formula q) = true.
Proof.
  intro Hq. apply delta0b_correct in Hq as [Wq Bq].
  assert (Wr : formula_wf TEA (ren eanf_truth_relation_slots q) = true) by (now rewrite formula_wf_ren).
  assert (Br : bounded (ren eanf_truth_relation_slots q)) by (now apply bounded_ren).
  apply delta0b_correct. split.
  - unfold eanf_truth_formula, eanf_truth_body. cbn [formula_wf And Iff bounded_forall].
    now rewrite Wr.
  - unfold eanf_truth_formula. apply arithmetic_bounded_and; [apply eap_h_diagram_bounded|].
    apply B_Imp; [apply B_Rel2|]. apply B_Imp; [apply B_Rel2|].
    apply bounded_forall_bounded, bounded_forall_bounded.
    unfold eanf_truth_body. repeat first [exact Br | apply ecs_assignment_bounded | apply bit_formula_bounded |
      apply B_Imp | apply B_Not | apply B_Rel2].
Qed.

Section Denotation.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eanf_truth_denote q rhoE E cap D slots stride truths :
  (forall depth a b, er_formula_denote M (er_extend M b (er_extend M a (er_extend M depth rhoE))) q <-> E depth a b) ->
  forall depth x y, er_formula_denote M
    (er_extend M y (er_extend M x (er_extend M depth (eanf_truth_env M cap D slots stride truths rhoE))))
      (eanf_truth_formula q) <-> eanf_truth_agreement M cap D slots stride truths E depth x y.
Proof.
  intros HE depth x y.
  pose (rho := er_extend M y (er_extend M x (er_extend M depth (eanf_truth_env M cap D slots stride truths rhoE)))).
  fold rho.
  assert (Er : forall a b, er_formula_denote M (er_extend M b (er_extend M a rho))
    (ren eanf_truth_relation_slots q) <-> E depth a b).
  { intros a b. rewrite (er_formula_denote_ren M A), <- (HE depth a b).
    apply er_formula_valuation_proper; [exact A|]. intros [|[|[|i]]]; apply er_eq_refl, A. }
  assert (Eb : forall a b, er_formula_denote M (er_extend M b (er_extend M a rho)) (eanf_truth_body q) <->
    (~er_order M stride a -> ~er_order M stride b ->
      ecs_assignment M a D slots -> ecs_assignment M b D slots -> E depth a b ->
      (ecs_truth M truths stride x a <-> ecs_truth M truths stride y b))).
  { intros a b. pose (tau := er_extend M b (er_extend M a rho)). fold tau.
    unfold eanf_truth_body.
    change (((~er_formula_denote M tau (le (Var 8) (Var 1))) ->
      (~er_formula_denote M tau (le (Var 8) (Var 0))) ->
      er_formula_denote M tau (ecs_assignment_formula (Var 1) (Var 6) (Var 7)) ->
      er_formula_denote M tau (ecs_assignment_formula (Var 0) (Var 6) (Var 7)) ->
      er_formula_denote M tau (ren eanf_truth_relation_slots q) ->
      er_formula_denote M tau (Iff (ecs_truth_formula (Var 9) (Var 8) (Var 3) (Var 1))
        (ecs_truth_formula (Var 9) (Var 8) (Var 2) (Var 0)))) <->
      (~er_order M stride a -> ~er_order M stride b ->
        ecs_assignment M a D slots -> ecs_assignment M b D slots -> E depth a b ->
        (ecs_truth M truths stride x a <-> ecs_truth M truths stride y b))).
    rewrite (er_le_values M A tau (Var 8) (Var 1) stride a ltac:(enc_eval A) ltac:(enc_eval A)),
      (er_le_values M A tau (Var 8) (Var 0) stride b ltac:(enc_eval A) ltac:(enc_eval A)),
      (ecs_assignment_denote M classic HM tau (Var 1) (Var 6) (Var 7) a D slots
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
      (ecs_assignment_denote M classic HM tau (Var 0) (Var 6) (Var 7) b D slots
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
    rewrite (er_iff_denote M classic),
      (ecs_truth_denote M classic HM tau (Var 9) (Var 8) (Var 3) (Var 1) truths stride x a
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
      (ecs_truth_denote M classic HM tau (Var 9) (Var 8) (Var 2) (Var 0) truths stride y b
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
    unfold tau. now rewrite Er. }
  assert (Ea : forall a, er_formula_denote M (er_extend M a rho)
    (bounded_forall (Var 7) (eanf_truth_body q)) <-> forall b, er_order M b stride ->
      ~er_order M stride a -> ~er_order M stride b ->
      ecs_assignment M a D slots -> ecs_assignment M b D slots -> E depth a b ->
      (ecs_truth M truths stride x a <-> ecs_truth M truths stride y b)).
  { intro a. rewrite (enc_bounded_forall_denote M A (er_extend M a rho) (Var 7) _ stride ltac:(enc_eval A)).
    setoid_rewrite (Eb a). reflexivity. }
  unfold eanf_truth_formula, eanf_truth_agreement. rewrite (er_and_denote M classic).
  change ((er_formula_denote M rho (eap_h_formula_graph (Var 0)) /\
    (er_formula_denote M rho (le (Var 1) (Var 3)) -> er_formula_denote M rho (le (Var 0) (Var 3)) ->
      er_formula_denote M rho (bounded_forall (Var 6) (bounded_forall (Var 7) (eanf_truth_body q))))) <->
    (eas_h_typed M false y /\ (er_order M x cap -> er_order M y cap ->
      forall a b, er_order M a stride -> er_order M b stride ->
        ~er_order M stride a -> ~er_order M stride b -> ecs_assignment M a D slots -> ecs_assignment M b D slots ->
        E depth a b -> (ecs_truth M truths stride x a <-> ecs_truth M truths stride y b)))).
  rewrite (eas_h_typed_denote M classic HM rho false (Var 0) y ltac:(enc_eval A)),
    (er_le_values M A rho (Var 1) (Var 3) x cap ltac:(enc_eval A) ltac:(enc_eval A)),
    (er_le_values M A rho (Var 0) (Var 3) y cap ltac:(enc_eval A) ltac:(enc_eval A)),
    (enc_bounded_forall_denote M A rho (Var 6) _ stride ltac:(enc_eval A)).
  setoid_rewrite Ea. split; intros [Ht H]; split; [exact Ht| |exact Ht|].
  - intros Hx Hy a b Ha Hb. exact (H Hx Hy a Ha b Hb).
  - intros Hx Hy a Ha b Hb. exact (H Hx Hy a b Ha Hb).
Qed.

Theorem eanf_truth_witness E cap D slots stride truths :
  (exists q rhoE, delta0b TEA q = true /\ forall depth a b,
    er_formula_denote M (er_extend M b (er_extend M a (er_extend M depth rhoE))) q <-> E depth a b) ->
  exists q rhoQ, delta0b TEA q = true /\ forall depth x y,
    er_formula_denote M (er_extend M y (er_extend M x (er_extend M depth rhoQ))) q <->
      eanf_truth_agreement M cap D slots stride truths E depth x y.
Proof.
  intros [q [rhoE [Hq HE]]]. exists (eanf_truth_formula q), (eanf_truth_env M cap D slots stride truths rhoE).
  split; [now apply eanf_truth_delta0|now apply eanf_truth_denote].
Qed.
End Denotation.
Print Assumptions eanf_truth_witness.
