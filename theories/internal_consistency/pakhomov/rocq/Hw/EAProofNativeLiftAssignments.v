(** An actual bounded relation between an assignment and its lifted suffix.
    The native lift depth is arbitrary and can grow under quantifiers. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas EARelationalSemantics EARelationalModelLaws
  EARelationalRecurrences EARelationalValueHelpers EANativeModelLaws EANativeOrder
  EANativeCodingSyntax EANativeEvalTactics EANativeFieldSemantics EANativeFields
  EAProofSyntaxTransformTerm EAProofNativeTransformValues
  EACodedSatisfactionTruncationSemantics EACodedSatisfactionTruncation.
Import ListNotations.
Unset Implicit Arguments.

Definition eant_lift_assignments_formula cap D depth base right := bounded_forall cap
  (bounded_forall (ren_term S cap) (bounded_forall (eapt_lift 2 D)
    (Imp (Eq (Var 1) (add (Var 2) (eapt_lift 3 depth)))
      (Iff (field_formula (eapt_lift 3 base) (eapt_lift 3 D) (Var 2) (Var 0))
        (field_formula (eapt_lift 3 right) (eapt_lift 3 D) (Var 1) (Var 0)))))).
Definition eant_lift_assignments_template :=
  eant_lift_assignments_formula (Var 3) (Var 4) (Var 2) (Var 1) (Var 0).
Definition eant_lift_assignments M cap D depth base right := forall i j v,
  er_order M i cap -> er_order M j cap -> er_order M v D -> er_addition M i depth j ->
    (ean_field M base D i v <-> ean_field M right D j v).

Theorem eant_lift_assignments_delta0 : delta0b TEA eant_lift_assignments_template = true.
Proof. reflexivity. Qed.
Theorem eant_lift_assignments_scoped : scoped 5 eant_lift_assignments_template = true.
Proof. reflexivity. Qed.

Section Denotation.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Local Opaque field_formula.

Theorem eant_lift_assignments_denote rho tcap tD td tb tr cap D depth base right :
  er_term_denote M rho tcap cap -> er_term_denote M rho tD D -> er_term_denote M rho td depth ->
  er_term_denote M rho tb base -> er_term_denote M rho tr right ->
  (er_formula_denote M rho (eant_lift_assignments_formula tcap tD td tb tr) <->
    eant_lift_assignments M cap D depth base right).
Proof.
  intros HC HD Hd Hb Hr. unfold eant_lift_assignments_formula.
  rewrite (enc_bounded_forall_denote M A rho tcap _ cap HC).
  assert (Ei : forall i, er_formula_denote M (er_extend M i rho)
    (bounded_forall (ren_term S tcap) (bounded_forall (eapt_lift 2 tD)
      (Imp (Eq (Var 1) (add (Var 2) (eapt_lift 3 td)))
        (Iff (field_formula (eapt_lift 3 tb) (eapt_lift 3 tD) (Var 2) (Var 0))
          (field_formula (eapt_lift 3 tr) (eapt_lift 3 tD) (Var 1) (Var 0)))))) <->
    forall j, er_order M j cap -> forall v, er_order M v D -> er_addition M i depth j ->
      (ean_field M base D i v <-> ean_field M right D j v)).
  { intro i. rewrite (enc_bounded_forall_denote M A (er_extend M i rho) (ren_term S tcap) _ cap ltac:(eant_eval A)).
    assert (Ej : forall j, er_formula_denote M (er_extend M j (er_extend M i rho))
      (bounded_forall (eapt_lift 2 tD)
        (Imp (Eq (Var 1) (add (Var 2) (eapt_lift 3 td)))
          (Iff (field_formula (eapt_lift 3 tb) (eapt_lift 3 tD) (Var 2) (Var 0))
            (field_formula (eapt_lift 3 tr) (eapt_lift 3 tD) (Var 1) (Var 0))))) <->
      forall v, er_order M v D -> er_addition M i depth j ->
        (ean_field M base D i v <-> ean_field M right D j v)).
    { intro j. rewrite (enc_bounded_forall_denote M A (er_extend M j (er_extend M i rho))
        (eapt_lift 2 tD) _ D ltac:(eant_eval A)).
      assert (Ev : forall v, er_formula_denote M (er_extend M v (er_extend M j (er_extend M i rho)))
        (Imp (Eq (Var 1) (add (Var 2) (eapt_lift 3 td)))
          (Iff (field_formula (eapt_lift 3 tb) (eapt_lift 3 tD) (Var 2) (Var 0))
            (field_formula (eapt_lift 3 tr) (eapt_lift 3 tD) (Var 1) (Var 0)))) <->
        (er_addition M i depth j -> (ean_field M base D i v <-> ean_field M right D j v))).
      { intro v. pose (tau := er_extend M v (er_extend M j (er_extend M i rho))). fold tau.
        change ((er_formula_denote M tau (Eq (Var 1) (add (Var 2) (eapt_lift 3 td))) ->
          er_formula_denote M tau
            (Iff (field_formula (eapt_lift 3 tb) (eapt_lift 3 tD) (Var 2) (Var 0))
              (field_formula (eapt_lift 3 tr) (eapt_lift 3 tD) (Var 1) (Var 0)))) <->
          (er_addition M i depth j -> (ean_field M base D i v <-> ean_field M right D j v))).
        rewrite (enc_eq_value M A tau (Var 1) (add (Var 2) (eapt_lift 3 td)) j ltac:(unfold tau; eant_eval A)),
          (erv_binary M A tau 0 (Var 2) (eapt_lift 3 td) i depth j ltac:(unfold tau; eant_eval A)
            ltac:(unfold tau; eant_eval A)), (er_iff_denote M classic),
          (ean_field_denote M classic A tau (eapt_lift 3 tb) (eapt_lift 3 tD) (Var 2) (Var 0) base D i v
            ltac:(unfold tau; eant_eval A) ltac:(unfold tau; eant_eval A) ltac:(unfold tau; eant_eval A) ltac:(unfold tau; eant_eval A)),
          (ean_field_denote M classic A tau (eapt_lift 3 tr) (eapt_lift 3 tD) (Var 1) (Var 0) right D j v
            ltac:(unfold tau; eant_eval A) ltac:(unfold tau; eant_eval A) ltac:(unfold tau; eant_eval A) ltac:(unfold tau; eant_eval A)).
        reflexivity. }
      setoid_rewrite Ev. reflexivity. }
    setoid_rewrite Ej. reflexivity. }
  setoid_rewrite Ei. unfold eant_lift_assignments. split.
  - intros H i j v Hi Hj Hv. exact (H i Hi j Hj v Hv).
  - intros H i Hi j Hj v Hv. exact (H i j v Hi Hj Hv).
Qed.

Theorem eant_lift_assignments_template_denote cap D depth base right :
  er_formula_denote M (er_extend M right (er_extend M base (er_extend M depth (enc_values M [cap;D]))))
    eant_lift_assignments_template <-> eant_lift_assignments M cap D depth base right.
Proof. unfold eant_lift_assignments_template. apply eant_lift_assignments_denote; eant_eval A. Qed.

Theorem eant_lift_assignments_depth_proper cap D depth next base right : er_equality M depth next ->
  (eant_lift_assignments M cap D depth base right <-> eant_lift_assignments M cap D next base right).
Proof.
  intro E. rewrite <- (eant_lift_assignments_template_denote cap D depth base right),
    <- (eant_lift_assignments_template_denote cap D next base right).
  apply er_formula_valuation_proper; [exact A|]. intros [|[|[|i]]]; assumption || apply er_eq_refl, A.
Qed.

Theorem eant_lift_assignments_zero cap D z base : er_zero M z -> eant_lift_assignments M cap D z base base.
Proof.
  intros Hz i j v Hi Hj Hv Hij.
  pose proof (proj1 (er_add_zero_iff M A (ean_model_base_laws M classic HM) i z j Hz) Hij) as Eji.
  exact (ean_field_proper M classic A base base D D i j v v
    (er_eq_refl M A base) (er_eq_refl M A D) (er_eq_sym M A j i Eji) (er_eq_refl M A v)).
Qed.

Theorem eant_lift_assignments_push cap D slots stride k depth next base right right' x :
  ~er_order M slots cap -> er_successor M k slots -> ecs_capacity M D k stride ->
  er_successor M depth next -> eant_lift_assignments M cap D depth base right ->
  ~er_order M D x -> ecs_truncated_push M right D stride x right' ->
  eant_lift_assignments M cap D next base right'.
Proof.
  intros Hslots Hkslots Hcapacity Hnext H Hx Hpush i j v Hi Hj Hv Hij.
  destruct (er_binary_total M A 0 i depth) as [pre Hpre].
  pose proof (proj1 (er_add_successor_iff M A (ean_model_base_laws M classic HM) i depth next pre j Hnext Hpre) Hij) as Hsj.
  assert (Hprecap : er_order M pre cap).
  { exact (ean_order_transitive M classic HM pre j cap (ean_successor_le M classic HM pre j Hsj) Hj). }
  assert (Hjlive : ~er_order M slots j).
  { intro Hbad. exact (Hslots (ean_order_transitive M classic HM slots j cap Hbad Hj)). }
  rewrite (ecs_truncated_push_access M classic HM right D stride x right' k slots pre j v
    Hkslots Hcapacity Hsj Hjlive Hx Hpush). exact (H i pre v Hi Hprecap Hv Hpre).
Qed.

End Denotation.
Print Assumptions eant_lift_assignments_template_denote.
Print Assumptions eant_lift_assignments_push.
Print Assumptions eant_lift_assignments_zero.
