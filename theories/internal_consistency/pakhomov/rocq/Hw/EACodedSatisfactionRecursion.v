(** Bounded causal Boolean recursion, proved using only the original guarded
    EA induction and Ackermann subset comprehension. No standard finiteness
    or externally decoded syntax is used. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeInduction EANativeOrder EANativeCodingSyntax EANativeFields
  EAAckermannBits EACodedSatisfactionAssignments EACodedSatisfactionBooleanRows
  EACodedSatisfactionRecursionSyntax EACodedSatisfactionRecursionSemantics.
Unset Implicit Arguments.

Section Recursion.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ecs_bits_agree_below n i a b : ~ er_order M n i -> ecs_bits_agree M n a b ->
  ecs_bits_agree M i a b.
Proof.
  intros Hni H j Hij. apply H. intro Hnj. apply Hni.
  exact (ean_order_transitive M classic HM n j i Hnj
    (ecs_strict_weak M classic HM j i Hij)).
Qed.

Lemma ecs_recursion_successor p rho n sn t : delta0b TEA p = true ->
  ecs_causal M p rho -> er_successor M n sn -> ecs_recursion M p rho n t ->
  exists u, ecs_recursion M p rho sn u /\ ecs_bits_agree M n t u.
Proof.
  intros Hp Hcausal Hsn [Ht Hrec].
  destruct (ecs_boolean_row_exists M classic HM (ecs_recursion_update p)
    (er_extend M n (er_extend M t rho)) sn (ecs_recursion_update_delta0 p Hp))
    as [u [Hu Hbits]].
  assert (E : forall i, eaa_member M i u <-> ~ er_order M sn i /\
    ((~ er_order M n i /\ eaa_member M i t) \/
      (er_equality M i n /\ ecs_bit_step M p rho n t))).
  { intro i. rewrite (Hbits i), (ecs_recursion_update_denote M classic HM p rho n t i).
    reflexivity. }
  assert (Hagree : ecs_bits_agree M n t u).
  { intros i Hi. rewrite E. assert (Hsi : ~ er_order M sn i).
    { intro H. apply Hi. exact (ean_order_transitive M classic HM n sn i
        (ean_successor_le M classic HM n sn Hsn) H). }
    assert (Hne : ~ er_equality M i n).
    { intro Eq. apply Hi. exact (proj2 (er_order_proper M A n n i n
        (er_eq_refl M A n) Eq) (ean_order_reflexive M classic HM n)). }
    tauto. }
  assert (Hnew : eaa_member M n u <-> ecs_bit_step M p rho n u).
  { rewrite E, <- (Hcausal n t u Hagree).
    pose proof (ean_order_reflexive M classic HM n) as Hnn.
    pose proof (ean_successor_strict M classic HM n sn Hsn) as Hstrict.
    pose proof (er_eq_refl M A n) as En. tauto. }
  exists u. split; [|exact Hagree]. split; [exact Hu|]. intros i Hi.
  destruct (eaa_classical_cases classic (er_order M n i)) as [Hni|Hni].
  - destruct (ean_order_discrete M classic HM n i sn Hsn Hni) as [Eq|Hbad]; [|contradiction].
    rewrite <- (eaa_member_proper M classic HM n i u u Eq (er_eq_refl M A u)),
      <- (ecs_bit_step_proper M HM p rho n i u u Eq (er_eq_refl M A u)). exact Hnew.
  - rewrite <- (Hagree i Hni), (Hrec i Hni).
    exact (Hcausal i t u (ecs_bits_agree_below n i t u Hni Hagree)).
Qed.

Theorem ecs_causal_table_exists p rho n : delta0b TEA p = true -> ecs_causal M p rho ->
  exists table, ecs_recursion M p rho n table.
Proof.
  intros Hp Hcausal. apply (ean_definable_induction M classic HM
    (fun n => exists table, ecs_recursion M p rho n table)).
  - exists (ecs_recursion_predicate p), rho. split.
    + exact (ecs_recursion_predicate_delta0 p Hp).
    + exact (ecs_recursion_predicate_denote M classic HM p rho).
  - intros z Hz. exists z. split; [exact (ean_zero_fits M classic HM z z Hz)|].
    intros i Hi. exfalso. exact (Hi (ean_zero_le M classic HM z i Hz)).
  - intros k sk Hsk [t Ht]. destruct (ecs_recursion_successor p rho k sk t Hp Hcausal Hsk Ht)
      as [u [Hu _]]. now exists u.
Qed.

End Recursion.

Print Assumptions ecs_recursion_successor.
Print Assumptions ecs_causal_table_exists.
