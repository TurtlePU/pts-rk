(** Causal recursion of bounded values. Every successor stage is a newly
    proved bounded tabulation copying prior fields and selecting the new one. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeInduction EANativeOrder EANativeCodingSyntax EANativeFieldSemantics EANativeFields
  EAAckermannBits EACodedSatisfactionAssignments EACodedSatisfactionTabulation
  EACodedSatisfactionRecursionSemantics EACodedSatisfactionFunctionSyntax EACodedSatisfactionFunctionSemantics.
Unset Implicit Arguments.

Section Recursion.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ecs_field_agree_of_value D i a b value : ean_field M a D i value -> ean_field M b D i value ->
  forall v, (ean_field M a D i v <-> ean_field M b D i v).
Proof.
  intros Ha Hb v. split; intro Hv.
  - exact (proj1 (ean_field_proper M classic A b b D D i i value v
      (er_eq_refl M A b) (er_eq_refl M A D) (er_eq_refl M A i)
      (ean_field_unique M classic HM a D i value v Ha Hv)) Hb).
  - exact (proj1 (ean_field_proper M classic A a a D D i i value v
      (er_eq_refl M A a) (er_eq_refl M A D) (er_eq_refl M A i)
      (ean_field_unique M classic HM b D i value v Hb Hv)) Ha).
Qed.

Lemma ecs_fields_agree_below D n i a b : ~er_order M n i -> ecs_fields_agree M D n a b ->
  ecs_fields_agree M D i a b.
Proof.
  intros Hni H j value Hij. apply H. intro Hnj. apply Hni.
  exact (ean_order_transitive M classic HM n j i Hnj (ecs_strict_weak M classic HM j i Hij)).
Qed.

Theorem ecs_function_successor p rho D n sn table : delta0b TEA p = true ->
  ecs_function_causal M p rho D ->
  (forall i t, exists v, ~er_order M D v /\ ecs_function_step M p rho i t v) ->
  er_successor M n sn -> ecs_function_table M p rho D n table ->
  exists u, ecs_function_table M p rho D sn u /\ ecs_fields_agree M D n table u.
Proof.
  intros Hp Hcausal Htotal Hsn [Hbound Hrec].
  assert (Hupdate : forall i, er_order M i n -> exists v, ~er_order M D v /\
    ecs_bit_step M (ecs_function_update p) (er_extend M n (er_extend M table (er_extend M D rho))) i v).
  { intros i Hi. destruct (eaa_classical_cases classic (er_order M n i)) as [Hni|Hni].
    - destruct (Htotal i table) as [v [Hv HR]]. exists v. split; [exact Hv|].
      apply (proj2 (ecs_function_update_denote M classic HM p rho D n table i v)). right. split; [|exact HR].
      exact (ean_order_antisymmetric M classic HM i n Hi Hni).
    - destruct (Hrec i Hni) as [v [Hv [Hfield HR]]]. exists v. split; [exact Hv|].
      apply (proj2 (ecs_function_update_denote M classic HM p rho D n table i v)). now left. }
  destruct (ecs_bounded_tabulation M classic HM (ecs_function_update p)
    (er_extend M n (er_extend M table (er_extend M D rho))) n D
    (ecs_function_update_delta0 p Hp) Hupdate) as [u [Hcap Hvalues]].
  assert (Hagree : ecs_fields_agree M D n table u).
  { intros i value Hi. destruct (Hvalues i (ecs_strict_weak M classic HM i n Hi)) as [v [Hv [Hfield HR]]].
    apply (proj1 (ecs_function_update_denote M classic HM p rho D n table i v)) in HR.
    destruct HR as [[_ Hcopy]|[E _]].
    - exact (ecs_field_agree_of_value D i table u v Hcopy Hfield value).
    - exfalso. apply Hi. exact (proj2 (er_order_proper M A n n i n (er_eq_refl M A n) E)
        (ean_order_reflexive M classic HM n)). }
  assert (Hnew : exists v, ~er_order M D v /\ ean_field M u D n v /\ ecs_function_step M p rho n u v).
  { destruct (Hvalues n (ean_order_reflexive M classic HM n)) as [v [Hv [Hfield HR]]].
    apply (proj1 (ecs_function_update_denote M classic HM p rho D n table n v)) in HR.
    destruct HR as [[Hbad _]|[_ HR]]; [exfalso; exact (Hbad (ean_order_reflexive M classic HM n))|].
    exists v. split; [exact Hv|]. split; [exact Hfield|]. exact (proj1 (Hcausal n table u v Hagree) HR). }
  exists u. split; [|exact Hagree]. split; [exact (Hcap sn Hsn)|]. intros i Hi.
  destruct (eaa_classical_cases classic (er_order M n i)) as [Hni|Hni].
  - destruct (ean_order_discrete M classic HM n i sn Hsn Hni) as [E|Hbad]; [|contradiction].
    destruct Hnew as [v [Hv [Hfield HR]]]. exists v. split; [exact Hv|]. split.
    + exact (proj1 (ean_field_proper M classic A u u D D n i v v
        (er_eq_refl M A u) (er_eq_refl M A D) E (er_eq_refl M A v)) Hfield).
    + exact (proj1 (ecs_function_step_proper M HM p rho n i u v v E (er_eq_refl M A v)) HR).
  - destruct (Hrec i Hni) as [v [Hv [Hfield HR]]]. exists v. split; [exact Hv|]. split.
    + exact (proj1 (Hagree i v Hni) Hfield).
    + exact (proj1 (Hcausal i table u v (ecs_fields_agree_below D n i table u Hni Hagree)) HR).
Qed.

Theorem ecs_causal_function_table_exists p rho D n : delta0b TEA p = true ->
  ecs_function_causal M p rho D ->
  (forall i t, exists v, ~er_order M D v /\ ecs_function_step M p rho i t v) ->
  exists table, ecs_function_table M p rho D n table.
Proof.
  intros Hp Hcausal Htotal. apply (ean_definable_induction M classic HM
    (fun n => exists table, ecs_function_table M p rho D n table)).
  - exists (ecs_function_predicate p), (er_extend M D rho). split.
    + exact (ecs_function_predicate_delta0 p Hp).
    + exact (ecs_function_predicate_denote M classic HM p rho D).
  - intros z Hz. exists z. split.
    + destruct (er_binary_total M A 1 D z) as [length Hlength].
      apply (proj2 (ean_sequence_bound_fits M HM z D z length Hlength)).
      exact (ean_zero_fits M classic HM z length Hz).
    + intros i Hi. exfalso. exact (Hi (ean_zero_le M classic HM z i Hz)).
  - intros k sk Hsk [table Htable]. destruct (ecs_function_successor p rho D k sk table
      Hp Hcausal Htotal Hsk Htable) as [u [Hu _]]. now exists u.
Qed.

Theorem ecs_function_table_access p rho D n table i value : ecs_function_table M p rho D n table ->
  ~er_order M n i -> ean_field M table D i value ->
  ~er_order M D value /\ ecs_function_step M p rho i table value.
Proof.
  intros [_ H] Hi Hvalue. destruct (H i Hi) as [v [Hv [Hfield HR]]].
  pose proof (ean_field_unique M classic HM table D i v value Hfield Hvalue) as E.
  split.
  - intro Hbad. apply Hv. exact (proj2 (er_order_proper M A D D v value (er_eq_refl M A D) E) Hbad).
  - exact (proj1 (ecs_function_step_proper M HM p rho i i table v value (er_eq_refl M A i) E) HR).
Qed.

End Recursion.

Print Assumptions ecs_function_successor.
Print Assumptions ecs_causal_function_table_exists.
Print Assumptions ecs_function_table_access.
