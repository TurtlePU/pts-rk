(** Native semantics of the typed term-row completion and its causality. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EAAckermannBits EACodedSatisfactionAssignments EACodedSatisfactionRowsSyntax
  EACodedSatisfactionAccess EACodedSatisfactionAddressBounds
  EACodedSatisfactionFunctionSemantics EACodedSatisfactionTermLocality EACodedSatisfactionTermsSyntax.
Import ListNotations.
Unset Implicit Arguments.

Definition ecs_term_candidate M cap D slots stride c w n B index table value :=
  exists code assignment, er_order M code cap /\ ~er_order M stride assignment /\
    ecs_address M stride code assignment index /\
    ecs_local_term M cap D slots stride table c w n B code assignment value.
Definition ecs_term_choice M cap D slots stride c w n B index table value :=
  ecs_term_candidate M cap D slots stride c w n B index table value \/
  (er_zero M value /\ forall u, ~ecs_term_candidate M cap D slots stride c w n B index table u).

Section Semantics.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ecs_term_candidate_row_denote cap D slots stride c w n B index table value code a :
  er_formula_denote M (er_extend M a (er_extend M code (er_extend M index
    (er_extend M value (er_extend M table (enc_values M [cap;D;slots;stride;c;w;n;B]))))))
    ecs_term_candidate_row <-> ecs_local_term M cap D slots stride table c w n B code a value.
Proof.
  unfold ecs_term_candidate_row. rewrite (er_formula_denote_ren M A).
  apply (er_formula_valuation_proper M A).
  intros [|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]];
    cbn [ecs_term_candidate_slots er_extend enc_values nth]; apply er_eq_refl, A.
Qed.
Local Opaque ecs_term_candidate_row.

Lemma ecs_term_candidate_matrix_denote cap D slots stride c w n B index table value code a :
  er_formula_denote M (er_extend M a (er_extend M code (er_extend M index
    (er_extend M value (er_extend M table (enc_values M [cap;D;slots;stride;c;w;n;B]))))))
    (And (Not (le (Var 8) (Var 0)))
      (And (Eq (Var 2) (ecs_address_term (Var 8) (Var 1) (Var 0))) ecs_term_candidate_row)) <->
  ~er_order M stride a /\ ecs_address M stride code a index /\
    ecs_local_term M cap D slots stride table c w n B code a value.
Proof.
  pose (rho := er_extend M a (er_extend M code (er_extend M index
    (er_extend M value (er_extend M table (enc_values M [cap;D;slots;stride;c;w;n;B])))))). fold rho.
  rewrite !(er_and_denote M classic).
  change (((~er_formula_denote M rho (le (Var 8) (Var 0))) /\
    er_formula_denote M rho (Eq (Var 2) (ecs_address_term (Var 8) (Var 1) (Var 0))) /\
    er_formula_denote M rho ecs_term_candidate_row) <->
    ~er_order M stride a /\ ecs_address M stride code a index /\
      ecs_local_term M cap D slots stride table c w n B code a value).
  rewrite (er_le_values M A rho (Var 8) (Var 0) stride a ltac:(enc_eval A) ltac:(enc_eval A)),
    (enc_eq_value M A rho (Var 2) (ecs_address_term (Var 8) (Var 1) (Var 0)) index ltac:(enc_eval A)),
    (ecs_address_denote M HM rho (Var 8) (Var 1) (Var 0) stride code a index
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
  apply and_iff_compat_l, and_iff_compat_l.
  exact (ecs_term_candidate_row_denote cap D slots stride c w n B index table value code a).
Qed.

Theorem ecs_term_candidate_denote cap D slots stride c w n B index table value :
  ecs_function_step M ecs_term_candidate_template (enc_values M [cap;D;slots;stride;c;w;n;B]) index table value <->
  ecs_term_candidate M cap D slots stride c w n B index table value.
Proof.
  unfold ecs_function_step, ecs_term_candidate_template, ecs_term_candidate.
  pose (rho := er_extend M index (er_extend M value (er_extend M table (enc_values M [cap;D;slots;stride;c;w;n;B])))). fold rho.
  rewrite (enc_bounded_exists_denote M classic A rho (Var 3) _ cap ltac:(enc_eval A)).
  assert (E : forall code, er_formula_denote M (er_extend M code rho)
    (bounded_exists (Var 7)
      (And (Not (le (Var 8) (Var 0)))
        (And (Eq (Var 2) (ecs_address_term (Var 8) (Var 1) (Var 0))) ecs_term_candidate_row))) <->
    exists a, ~er_order M stride a /\ ecs_address M stride code a index /\
      ecs_local_term M cap D slots stride table c w n B code a value).
  { intro code. rewrite (enc_bounded_exists_denote M classic A (er_extend M code rho) (Var 7) _ stride ltac:(enc_eval A)).
    split.
    - intros [a [_ H]]. exists a. exact (proj1 (ecs_term_candidate_matrix_denote cap D slots stride c w n B index table value code a) H).
    - intros [a [Ha H]]. exists a. split; [now apply ecs_strict_weak|].
      apply (proj2 (ecs_term_candidate_matrix_denote cap D slots stride c w n B index table value code a)). auto. }
  split.
  - intros [code [Hcode H]]. destruct (proj1 (E code) H) as [a Ha]. exists code,a. auto.
  - intros [code [a [Hcode Ha]]]. exists code. split; [exact Hcode|]. apply (proj2 (E code)). now exists a.
Qed.

Theorem ecs_term_candidate_bound cap D slots stride c w n B index table value :
  ecs_term_candidate M cap D slots stride c w n B index table value -> ~er_order M D value.
Proof.
  intros [code [a [_ [_ [_ H]]]]]. exact (ecs_local_term_bound M classic HM cap D slots stride table c w n B code a value H).
Qed.

Lemma ecs_term_candidate_test_denote cap D slots stride c w n B index table value u :
  er_formula_denote M (er_extend M u (er_extend M index
    (er_extend M value (er_extend M table (enc_values M [cap;D;slots;stride;c;w;n;B])))))
    ecs_term_candidate_test <-> ecs_term_candidate M cap D slots stride c w n B index table u.
Proof.
  rewrite <- (ecs_term_candidate_denote cap D slots stride c w n B index table u).
  unfold ecs_term_candidate_test, ecs_function_step. rewrite (er_formula_denote_ren M A).
  apply (er_formula_valuation_proper M A). intros [|[|j]]; cbn [ecs_term_test_slots er_extend]; apply er_eq_refl, A.
Qed.
Local Opaque ecs_term_candidate_template ecs_term_candidate_test.

Theorem ecs_term_choice_denote cap D slots stride c w n B index table value :
  ecs_function_step M ecs_term_choice_template (enc_values M [cap;D;slots;stride;c;w;n;B]) index table value <->
  ecs_term_choice M cap D slots stride c w n B index table value.
Proof.
  pose (rho := er_extend M index (er_extend M value (er_extend M table (enc_values M [cap;D;slots;stride;c;w;n;B])))).
  unfold ecs_function_step, ecs_term_choice_template. fold rho.
  rewrite (er_or_denote M classic), (er_and_denote M classic).
  assert (HC : er_formula_denote M rho ecs_term_candidate_template <->
    ecs_term_candidate M cap D slots stride c w n B index table value).
  { exact (ecs_term_candidate_denote cap D slots stride c w n B index table value). }
  assert (HE : er_formula_denote M rho (bounded_exists (Var 4) ecs_term_candidate_test) <->
    exists u, ecs_term_candidate M cap D slots stride c w n B index table u).
  { rewrite (enc_bounded_exists_denote M classic A rho (Var 4) _ D ltac:(enc_eval A)). split.
    - intros [u [_ H]]. exists u. exact (proj1 (ecs_term_candidate_test_denote cap D slots stride c w n B index table value u) H).
    - intros [u H]. exists u. split.
      + apply (ecs_strict_weak M classic HM). exact (ecs_term_candidate_bound cap D slots stride c w n B index table u H).
      + exact (proj2 (ecs_term_candidate_test_denote cap D slots stride c w n B index table value u) H). }
  change ((er_formula_denote M rho ecs_term_candidate_template \/
    (er_formula_denote M rho (Eq (Var 1) zero) /\
      ~er_formula_denote M rho (bounded_exists (Var 4) ecs_term_candidate_test))) <->
    ecs_term_choice M cap D slots stride c w n B index table value).
  rewrite HC, HE, (enc_eq_value M A rho (Var 1) zero value ltac:(enc_eval A)).
  unfold ecs_term_choice. change ((ecs_term_candidate M cap D slots stride c w n B index table value \/
    (er_zero M value /\ ~exists u, ecs_term_candidate M cap D slots stride c w n B index table u)) <->
    ecs_term_candidate M cap D slots stride c w n B index table value \/
    (er_zero M value /\ forall u, ~ecs_term_candidate M cap D slots stride c w n B index table u)).
  split.
  - intros [H|[Hz Hnone]]; [now left|]. right. split; [exact Hz|].
    intros u Hu. apply Hnone. now exists u.
  - intros [H|[Hz Hnone]]; [now left|]. right. split; [exact Hz|].
    intros [u Hu]. exact (Hnone u Hu).
Qed.

Theorem ecs_term_candidate_local cap D slots stride c w n B index T U value :
  ecs_fields_agree M D index T U ->
  (ecs_term_candidate M cap D slots stride c w n B index T value <->
   ecs_term_candidate M cap D slots stride c w n B index U value).
Proof.
  intro Hagree. unfold ecs_term_candidate.
  assert (E : forall code a, ~er_order M stride a -> ecs_address M stride code a index ->
    (ecs_local_term M cap D slots stride T c w n B code a value <->
     ecs_local_term M cap D slots stride U c w n B code a value)).
  { intros code a Ha Haddress. apply (ecs_local_term_local M classic HM cap D slots stride T U c w n B code a value); [exact Ha|].
    intros child b v Hchild Hb. destruct (ecs_address_total M HM stride child b) as [j Hj].
    rewrite (ecs_value_at M classic HM T D stride child b v j Hj),
      (ecs_value_at M classic HM U D stride child b v j Hj).
    apply Hagree. exact (ecs_child_address_lower M classic HM stride child code b a j index Hchild Hb Hj Haddress). }
  split; intros [code [a [Hcode [Ha [Haddress H]]]]]; exists code,a; repeat split; try assumption.
  - exact (proj1 (E code a Ha Haddress) H).
  - exact (proj2 (E code a Ha Haddress) H).
Qed.

Theorem ecs_term_choice_causal cap D slots stride c w n B :
  ecs_function_causal M ecs_term_choice_template (enc_values M [cap;D;slots;stride;c;w;n;B]) D.
Proof.
  intros index T U value Hagree. rewrite !ecs_term_choice_denote. unfold ecs_term_choice.
  rewrite (ecs_term_candidate_local cap D slots stride c w n B index T U value Hagree).
  assert (E : (forall u, ~ecs_term_candidate M cap D slots stride c w n B index T u) <->
    (forall u, ~ecs_term_candidate M cap D slots stride c w n B index U u)).
  { split; intros H u Hbad; apply (H u).
    - exact (proj2 (ecs_term_candidate_local cap D slots stride c w n B index T U u Hagree) Hbad).
    - exact (proj1 (ecs_term_candidate_local cap D slots stride c w n B index T U u Hagree) Hbad). }
  now rewrite E.
Qed.

Theorem ecs_term_choice_total cap D slots stride c w n B z : er_zero M z -> ~er_order M D z ->
  forall index table, exists value, ~er_order M D value /\
    ecs_function_step M ecs_term_choice_template (enc_values M [cap;D;slots;stride;c;w;n;B]) index table value.
Proof.
  intros Hz HD index table.
  destruct (eaa_classical_cases classic (exists value, ecs_term_candidate M cap D slots stride c w n B index table value))
    as [[value H]|Hnone].
  - exists value. split; [exact (ecs_term_candidate_bound cap D slots stride c w n B index table value H)|].
    apply ecs_term_choice_denote. now left.
  - exists z. split; [exact HD|]. apply ecs_term_choice_denote. right. split; [exact Hz|].
    intros u Hu. apply Hnone. now exists u.
Qed.

Theorem ecs_term_candidate_at cap D slots stride c w n B table code a index value :
  er_order M code cap -> ~er_order M stride a -> ecs_address M stride code a index ->
  (ecs_term_candidate M cap D slots stride c w n B index table value <->
   ecs_local_term M cap D slots stride table c w n B code a value).
Proof.
  intros Hcode Ha Haddress. split.
  - intros [code' [a' [_ [Ha' [Haddress' H]]]]].
    destruct (ecs_address_injective M classic HM stride code' code a' a index Ha' Ha Haddress' Haddress) as [Ec Ea].
    exact (proj1 (ecs_local_term_proper M HM cap D slots stride table c w n B code' code a' a value value
      Ec Ea (er_eq_refl M A value)) H).
  - intro H. exists code,a. auto.
Qed.

End Semantics.

Print Assumptions ecs_term_candidate_denote.
Print Assumptions ecs_term_choice_denote.
Print Assumptions ecs_term_choice_causal.
Print Assumptions ecs_term_choice_total.
Print Assumptions ecs_term_candidate_at.
