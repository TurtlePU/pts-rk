(** Bounded relational tabulation without choice. Native bounded induction
    selects a value at each model index and packs the selected values. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EARelationalRecurrences EANativeInduction EANativeModelLaws EANativeOrder
  EANativePredecessor EANativeFieldSemantics EANativeFields EANativeCodingSyntax
  EAAckermannComprehensionAlgebra EACodedSatisfactionAssignments
  EACodedSatisfactionRecursionSemantics EACodedSatisfactionTabulationSyntax
  EACodedSatisfactionTabulationSemantics.
Unset Implicit Arguments.

Section Tabulation.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Let Base := ean_model_base_laws M classic HM.

Lemma ecs_tabulation_zero_value p rho k i v : er_zero M i -> ecs_bit_step M p rho k v ->
  eaa_predicate_at M p (er_extend M v rho) k i.
Proof.
  intros Hi H. exists k. split; [|exact H].
  exact (proj2 (er_add_zero_iff M A Base k i k Hi) (er_eq_refl M A k)).
Qed.

Theorem ecs_tabulation_stage_exists p rho C D n : delta0b TEA p = true ->
  (forall i, er_order M i C -> exists v, ~er_order M D v /\ ecs_bit_step M p rho i v) ->
  ecs_tabulation_stage M p rho C D n.
Proof.
  intros Hp Htotal. apply (ean_definable_induction M classic HM (ecs_tabulation_stage M p rho C D)).
  - exists (ecs_tabulation_predicate p), (er_extend M C (er_extend M D rho)). split.
    + exact (ecs_tabulation_predicate_delta0 p Hp).
    + exact (ecs_tabulation_predicate_denote M classic HM p rho C D).
  - intros z Hz k Hk Hsum. destruct (Htotal k Hk) as [v [Hv HR]].
    pose proof (ecs_value_fits M classic HM v D Hv) as Hfit. exists v. split.
    + intros sz Hsz. exact (ean_sequence_bound_single M classic HM v D z sz Hz Hsz Hfit).
    + intros i Hi. assert (Hiz : er_zero M i).
      { exact (proj2 (er_zero_proper M A i z (proj1 (erb_order_zero M Base i z Hz) Hi)) Hz). }
      exists v. split; [exact Hv|]. split.
      * exact (ean_field_small M classic HM v D i Hiz Hfit).
      * exact (ecs_tabulation_zero_value p rho k i v Hiz HR).
  - intros n' sn Hsn IH k Hk Hsum.
    destruct (er_unary_total M A 0 k) as [sk Hsk].
    pose proof (eaa_sum_le_shift M classic HM k sk n' sn C Hsk Hsn Hsum) as Hshift.
    destruct (IH sk (eaa_sum_le_left M classic HM sk n' C Hshift) Hshift) as [d [Hd Hpre]].
    destruct (Htotal k Hk) as [v [Hv HR]].
    pose proof (ecs_value_fits M classic HM v D Hv) as Hfit.
    destruct (ean_prepend_total M HM d D v) as [table Htable]. exists table. split.
    + intros ssn Hssn. exact (ean_prepend_bound M classic HM d D v table sn ssn Hssn
        (Hd sn Hsn) Hfit Htable).
    + intros i Hi. destruct (ean_predecessor_cases M classic HM i) as [Hiz|[j [_ Hji]]].
      * exists v. split; [exact Hv|]. split.
        -- exact (ean_prepend_first M classic HM d D v table i Hiz Hfit Htable).
        -- exact (ecs_tabulation_zero_value p rho k i v Hiz HR).
      * pose proof (proj2 (ean_successor_order M classic HM j n' i sn Hji Hsn) Hi) as Hj.
        destruct (Hpre j Hj) as [u [Hu [Hfield Hrelation]]]. exists u. split; [exact Hu|]. split.
        -- exact (ean_prepend_field M classic HM d D v table j i u Hji Hfit Htable Hfield).
        -- exact (proj1 (eaa_predicate_at_shift M classic HM p (er_extend M u rho) k sk j i Hsk Hji) Hrelation).
Qed.

Theorem ecs_bounded_tabulation p rho C D : delta0b TEA p = true ->
  (forall i, er_order M i C -> exists v, ~er_order M D v /\ ecs_bit_step M p rho i v) ->
  exists table,
    (forall sC, er_successor M C sC -> ean_sequence_bound M table D sC) /\
    forall i, er_order M i C -> exists v, ~er_order M D v /\
      ean_field M table D i v /\ ecs_bit_step M p rho i v.
Proof.
  intros Hp Htotal. destruct (er_zero_total M A) as [z Hz].
  assert (Hsum : eaa_sum_le M z C C).
  { exists C. split; [|apply ean_order_reflexive; assumption].
    exact (proj2 (eaa_add_zero_left M classic HM z C C Hz) (er_eq_refl M A C)). }
  destruct (ecs_tabulation_stage_exists p rho C D C Hp Htotal z
    (ean_zero_le M classic HM z C Hz) Hsum) as [table [Hcap Htable]].
  exists table. split; [exact Hcap|]. intros i Hi.
  destruct (Htable i Hi) as [v [Hv [Hfield HR]]]. exists v. split; [exact Hv|]. split; [exact Hfield|].
  exact (proj1 (eaa_predicate_at_zero M classic HM p (er_extend M v rho) z i Hz) HR).
Qed.

End Tabulation.

Print Assumptions ecs_tabulation_stage_exists.
Print Assumptions ecs_bounded_tabulation.
