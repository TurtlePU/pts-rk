(** Native denotation and causality of the complete coded H Boolean table.
    The local clauses remain literal numeric constructor tests. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EAAckermannBits EACodedSatisfactionAssignments EACodedSatisfactionRowsSyntax
  EACodedSatisfactionAccess EACodedSatisfactionTruthRows EACodedSatisfactionAddressBounds EACodedSatisfactionLocality
  EACodedSatisfactionRecursionSemantics EACodedSatisfactionTablesSyntax.
Import ListNotations.
Unset Implicit Arguments.

(** Preserve the historical name; the literal template is shared with its adequacy. *)
Definition ecs_local_truth := @EACodedSatisfactionTruthRows.ecs_local_truth.

Definition ecs_truth_step_relation M cap D stride values index table :=
  exists code assignment, er_order M code cap /\ ~ er_order M stride assignment /\
    ecs_address M stride code assignment index /\
    ecs_local_truth M cap D stride values table code assignment.

Section Semantics.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ecs_local_truth_proper cap D stride values table code code' a a' :
  er_equality M code code' -> er_equality M a a' ->
  (ecs_local_truth M cap D stride values table code a <->
   ecs_local_truth M cap D stride values table code' a').
Proof.
  intros Ec Ea. apply (er_formula_valuation_proper M A).
  intros [|[|j]]; cbn [enc_values nth]; assumption || apply er_eq_refl, A.
Qed.

Theorem ecs_local_truth_local cap D stride values T U code assignment :
  ~ er_order M stride assignment ->
  (forall child a, ~ er_order M code child -> ~ er_order M stride a ->
    (ecs_truth M T stride child a <-> ecs_truth M U stride child a)) ->
  (ecs_local_truth M cap D stride values T code assignment <->
   ecs_local_truth M cap D stride values U code assignment).
Proof.
  intros Hsmall Hlocal.
  pose (rho := enc_values M [assignment;code;cap;D;stride;values;T;U]).
  pose (f := fun j => match j with 0|1|2|3|4|5|6 => j | _ => S j end).
  pose (g := fun j => match j with 0|1|2|3|4|5 => j | 6 => 7 | _ => S j end).
  assert (ET : er_formula_denote M rho (ren f ecs_truth_row_template) <->
    ecs_local_truth M cap D stride values T code assignment).
  { rewrite (er_formula_denote_ren M A). apply (er_formula_valuation_proper M A).
    intros [|[|[|[|[|[|[|j]]]]]]]; cbn [f rho enc_values nth]; apply er_eq_refl, A. }
  assert (EU : er_formula_denote M rho (ren g ecs_truth_row_template) <->
    ecs_local_truth M cap D stride values U code assignment).
  { rewrite (er_formula_denote_ren M A). apply (er_formula_valuation_proper M A).
    intros [|[|[|[|[|[|[|j]]]]]]]; cbn [g rho enc_values nth]; apply er_eq_refl, A. }
  rewrite <- ET, <- EU, !ecs_truth_row_template_ren.
  apply (ecs_truth_row_local M classic HM rho (Var 2) (Var 3) (Var 4) (Var 5)
    (Var 6) (Var 7) (Var 1) (Var 0) cap D stride T U code assignment);
    enc_eval A || assumption.
Qed.

Lemma ecs_truth_step_row_denote cap D stride values index table code a :
  er_formula_denote M (er_extend M a (er_extend M code
    (er_extend M index (er_extend M table (enc_values M [cap;D;stride;values])))))
    ecs_truth_step_row <-> ecs_local_truth M cap D stride values table code a.
Proof.
  unfold ecs_truth_step_row. rewrite (er_formula_denote_ren M A).
  apply (er_formula_valuation_proper M A).
  intros [|[|[|[|[|[|[|j]]]]]]]; cbn [ecs_truth_step_slots er_extend enc_values nth]; apply er_eq_refl, A.
Qed.

Local Opaque ecs_truth_step_row.

Lemma ecs_truth_step_matrix_denote cap D stride values index table code a :
  er_formula_denote M (er_extend M a (er_extend M code
    (er_extend M index (er_extend M table (enc_values M [cap;D;stride;values])))))
    (And (Not (le (Var 6) (Var 0)))
      (And (Eq (Var 2) (ecs_address_term (Var 6) (Var 1) (Var 0))) ecs_truth_step_row)) <->
  ~ er_order M stride a /\ ecs_address M stride code a index /\
    ecs_local_truth M cap D stride values table code a.
Proof.
  pose (rho := er_extend M a (er_extend M code
    (er_extend M index (er_extend M table (enc_values M [cap;D;stride;values]))))). fold rho.
  rewrite !(er_and_denote M classic).
  change (((~er_formula_denote M rho (le (Var 6) (Var 0))) /\
    er_formula_denote M rho (Eq (Var 2) (ecs_address_term (Var 6) (Var 1) (Var 0))) /\
    er_formula_denote M rho ecs_truth_step_row) <->
    ~er_order M stride a /\ ecs_address M stride code a index /\
      ecs_local_truth M cap D stride values table code a).
  rewrite (er_le_values M A rho (Var 6) (Var 0) stride a ltac:(enc_eval A) ltac:(enc_eval A)),
    (enc_eq_value M A rho (Var 2) (ecs_address_term (Var 6) (Var 1) (Var 0)) index ltac:(enc_eval A)),
    (ecs_address_denote M HM rho (Var 6) (Var 1) (Var 0) stride code a index
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
  apply and_iff_compat_l, and_iff_compat_l.
  exact (ecs_truth_step_row_denote cap D stride values index table code a).
Qed.

Theorem ecs_truth_step_denote cap D stride values index table :
  ecs_bit_step M ecs_truth_step_template (enc_values M [cap;D;stride;values]) index table <->
  ecs_truth_step_relation M cap D stride values index table.
Proof.
  unfold ecs_bit_step, ecs_truth_step_template, ecs_truth_step_relation.
  pose (rho := er_extend M index (er_extend M table (enc_values M [cap;D;stride;values]))). fold rho.
  rewrite (enc_bounded_exists_denote M classic A rho (Var 2) _ cap ltac:(enc_eval A)).
  assert (E : forall code, er_formula_denote M (er_extend M code rho)
    (bounded_exists (Var 5)
      (And (Not (le (Var 6) (Var 0)))
        (And (Eq (Var 2) (ecs_address_term (Var 6) (Var 1) (Var 0))) ecs_truth_step_row))) <->
    exists a, ~er_order M stride a /\ ecs_address M stride code a index /\
      ecs_local_truth M cap D stride values table code a).
  { intro code. rewrite (enc_bounded_exists_denote M classic A (er_extend M code rho) (Var 5) _ stride
      ltac:(enc_eval A)). split.
    - intros [a [_ H]]. exists a. apply (proj1 (ecs_truth_step_matrix_denote cap D stride values index table code a)), H.
    - intros [a [Ha H]]. exists a. split; [now apply ecs_strict_weak|].
      apply (proj2 (ecs_truth_step_matrix_denote cap D stride values index table code a)). auto. }
  split.
  - intros [code [Hcode H]]. destruct (proj1 (E code) H) as [a Ha]. exists code,a. auto.
  - intros [code [a [Hcode Ha]]]. exists code. split; [exact Hcode|]. apply (proj2 (E code)). now exists a.
Qed.

Theorem ecs_truth_step_causal cap D stride values :
  ecs_causal M ecs_truth_step_template (enc_values M [cap;D;stride;values]).
Proof.
  intros index T U Hagree. rewrite !ecs_truth_step_denote.
  unfold ecs_truth_step_relation.
  assert (E : forall code a, ~er_order M stride a -> ecs_address M stride code a index ->
    (ecs_local_truth M cap D stride values T code a <->
     ecs_local_truth M cap D stride values U code a)).
  { intros code a Ha Haddress. apply ecs_local_truth_local; [exact Ha|].
    intros child b Hchild Hb. destruct (ecs_address_total M HM stride child b) as [j Hj].
    rewrite (ecs_truth_at M classic HM T stride child b j Hj),
      (ecs_truth_at M classic HM U stride child b j Hj).
    apply Hagree. exact (ecs_child_address_lower M classic HM stride child code b a j index Hchild Hb Hj Haddress). }
  split; intros [code [a [Hcode [Ha [Haddress H]]]]]; exists code,a; repeat split; try assumption.
  - exact (proj1 (E code a Ha Haddress) H).
  - exact (proj2 (E code a Ha Haddress) H).
Qed.

Theorem ecs_truth_step_at cap D stride values table code a index :
  er_order M code cap -> ~er_order M stride a -> ecs_address M stride code a index ->
  (ecs_truth_step_relation M cap D stride values index table <->
   ecs_local_truth M cap D stride values table code a).
Proof.
  intros Hcode Ha Haddress. split.
  - intros [c [b [Hc [Hb [Haddress' H]]]]].
    destruct (ecs_address_injective M classic HM stride c code b a index Hb Ha Haddress' Haddress) as [Ec Eb].
    exact (proj1 (ecs_local_truth_proper cap D stride values table c code b a Ec Eb) H).
  - intro H. exists code,a. auto.
Qed.

End Semantics.

Print Assumptions ecs_local_truth_local.
Print Assumptions ecs_truth_step_denote.
Print Assumptions ecs_truth_step_causal.
Print Assumptions ecs_truth_step_at.
