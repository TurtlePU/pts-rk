(** Every member of a represented ordinal has a represented native index.
    A displayed Delta0 invariant enumerates members by fields of the same
    trace, so this statement also holds at nonstandard indices. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
  EANativeInduction EANativeModelLaws EANativeOrder EANativeAddition EANativeDivision
  EANativeCodingSyntax EANativeFieldSemantics EANativeFields EANativeRecoding EANativeEvalTactics
  EANativeTowerShift EABoundedReverseInduction EAAckermannSyntax EAAckermannBits
  EAAckermannNumerals EAAckermannOrdinalSemantics EAAckermannOrdinalTrace
  EAAckermannOrdinalSuffix EAAckermannOrdinalAgreement.
Unset Implicit Arguments.

Definition eao_enumerated_fields M c w n r i := forall x,
  ean_field M c w i x -> eaa_member M r x ->
  exists j, er_order M j n /\ ~er_order M j i /\ ean_field M c w j r.
Definition eao_enumeration_formula := bounded_forall (Var 1)
  (Imp (field_formula (Var 2) (Var 3) (Var 1) (Var 0))
    (Imp (eaa_member_formula (Var 5) (Var 0))
      (bounded_exists (Var 4)
        (And (Not (le (Var 0) (Var 2))) (field_formula (Var 3) (Var 4) (Var 0) (Var 6)))))).
Lemma eao_enumeration_delta0 : delta0b TEA eao_enumeration_formula = true.
Proof. reflexivity. Qed.
Lemma eao_enumeration_scoped : scoped 5 eao_enumeration_formula = true.
Proof. reflexivity. Qed.

Section Interval.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eao_enumeration_denote rho c w n r i :
  er_formula_denote M (er_extend M i (er_extend M c (er_extend M w
    (er_extend M n (er_extend M r rho))))) eao_enumeration_formula <->
  eao_enumerated_fields M c w n r i.
Proof.
  pose (tau := er_extend M i (er_extend M c (er_extend M w
    (er_extend M n (er_extend M r rho))))). fold tau.
  unfold eao_enumeration_formula.
  rewrite (enc_bounded_forall_denote M A tau (Var 1) _ c ltac:(enc_eval A)).
  assert (E : forall x, er_formula_denote M (er_extend M x tau)
      (Imp (field_formula (Var 2) (Var 3) (Var 1) (Var 0))
        (Imp (eaa_member_formula (Var 5) (Var 0))
          (bounded_exists (Var 4)
            (And (Not (le (Var 0) (Var 2))) (field_formula (Var 3) (Var 4) (Var 0) (Var 6)))))) <->
      (ean_field M c w i x -> eaa_member M r x ->
        exists j, er_order M j n /\ ~er_order M j i /\ ean_field M c w j r)).
  { intro x. change ((er_formula_denote M (er_extend M x tau)
        (field_formula (Var 2) (Var 3) (Var 1) (Var 0)) ->
      er_formula_denote M (er_extend M x tau) (eaa_member_formula (Var 5) (Var 0)) ->
      er_formula_denote M (er_extend M x tau)
        (bounded_exists (Var 4)
          (And (Not (le (Var 0) (Var 2))) (field_formula (Var 3) (Var 4) (Var 0) (Var 6))))) <->
      (ean_field M c w i x -> eaa_member M r x ->
        exists j, er_order M j n /\ ~er_order M j i /\ ean_field M c w j r)).
    rewrite (ean_field_denote M classic A (er_extend M x tau)
      (Var 2) (Var 3) (Var 1) (Var 0) c w i x
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
      (eaa_member_denote M classic HM (er_extend M x tau) (Var 5) (Var 0) r x
        ltac:(enc_eval A) ltac:(enc_eval A)),
      (enc_bounded_exists_denote M classic A (er_extend M x tau) (Var 4) _ n ltac:(enc_eval A)).
    assert (F : forall j, er_formula_denote M (er_extend M j (er_extend M x tau))
        (And (Not (le (Var 0) (Var 2))) (field_formula (Var 3) (Var 4) (Var 0) (Var 6))) <->
        (~er_order M j i /\ ean_field M c w j r)).
    { intro j. rewrite (er_and_denote M classic),
        (ean_field_denote M classic A (er_extend M j (er_extend M x tau))
          (Var 3) (Var 4) (Var 0) (Var 6) c w j r
          ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
      change ((~er_formula_denote M (er_extend M j (er_extend M x tau)) (le (Var 0) (Var 2))) /\
        ean_field M c w j r <-> ~er_order M j i /\ ean_field M c w j r).
      rewrite (ean_le_variables M A). reflexivity. }
    setoid_rewrite F. reflexivity. }
  setoid_rewrite E. split.
  - intros H x Hx. exact (H x (ean_field_bound M classic HM c w i x Hx) Hx).
  - intros H x _ Hx. exact (H x Hx).
Qed.

Lemma eao_enumeration_definable c w n r : ean_bounded_definable M (eao_enumerated_fields M c w n r).
Proof.
  exists eao_enumeration_formula,
    (er_extend M c (er_extend M w (er_extend M n (er_extend M r (fun _ => er_default M))))).
  split; [exact eao_enumeration_delta0|]. apply eao_enumeration_denote.
Qed.

Theorem eao_trace_member_enumerate c w n B : eao_trace M c w n B ->
  forall r i, er_order M i n -> eao_enumerated_fields M c w n r i.
Proof.
  intros (z & sn & Hz & Hsn & Hcap & Hlast & Hhead & Hedges) r.
  apply (ean_bounded_reverse_induction M classic HM (eao_enumerated_fields M c w n r) n).
  - apply eao_enumeration_definable.
  - intros x Hx Hmem. exfalso. apply (eaa_member_zero M classic HM r z Hz).
    exact (proj1 (eaa_member_proper M classic HM r r x z (er_eq_refl M A r)
      (ean_field_unique M classic HM c w n x z Hx Hlast)) Hmem).
  - intros i si Hi Hsi Hsin IH x Hx Hmem.
    destruct (Hedges i si Hi Hsi Hsin) as (u & v & Hu & Hv & Hfu & Hfv & Hsucc).
    pose proof (proj1 (eaa_member_proper M classic HM r r x v (er_eq_refl M A r)
      (ean_field_unique M classic HM c w i x v Hx Hfv)) Hmem) as Hmemv.
    destruct (proj1 (Hsucc r) Hmemv) as [E|Hmemu].
    + exists si. split; [exact Hsin|]. split; [exact (ean_successor_strict M classic HM i si Hsi)|].
      exact (enc_field_output M classic HM c w si u r (er_eq_sym M A r u E) Hfu).
    + destruct (IH u Hfu Hmemu) as (j & Hjn & Hjsi & Hfj).
      exists j. split; [exact Hjn|]. split; [|exact Hfj].
      intro Hji. apply Hjsi. exact (ean_order_transitive M classic HM j i si Hji
        (ean_successor_le M classic HM i si Hsi)).
Qed.

Theorem eao_ordinal_member_index n a x : eao_ordinal M n a -> eaa_member M x a ->
  exists k, ~er_order M n k /\ eao_ordinal M k x.
Proof.
  intros (c & w & B & z & Hz & Htrace & Hhead) Hmem.
  destruct (eao_trace_member_enumerate c w n B Htrace x z
    (ean_zero_le M classic HM z n Hz) a Hhead Hmem) as (j & Hjn & Hjz & Hfj).
  destruct (ean_add_interval M classic HM j n Hjn) as [k Hjk].
  exists k. split.
  - pose proof (ean_add_commutative M classic HM j k n Hjk) as Hkj.
    assert (Hkz : er_addition M k z k).
    { apply (proj2 (er_add_zero_iff M A (ean_model_base_laws M classic HM) k z k Hz)), er_eq_refl, A. }
    intro Hnk. apply Hjz. exact (proj1 (ean_add_order_left M classic HM k j z n k Hkj Hkz) Hnk).
  - exact (eao_trace_suffix M classic HM c w n B z j k x Hz Htrace Hjk Hfj).
Qed.

Theorem eao_ordinal_members_exact n a : eao_ordinal M n a -> forall x,
  (eaa_member M x a <-> exists k, ~er_order M n k /\ eao_ordinal M k x).
Proof.
  intros Ha x. split; [apply (eao_ordinal_member_index n a x Ha)|].
  intros (k & Hkn & Hx). exact (proj2 (eao_ordinal_member M classic HM k n x a Hx Ha) Hkn).
Qed.

Theorem eao_ordinal_interval n a x : eao_ordinal M n a ->
  (eaa_member M x a \/ er_equality M x a) ->
  exists k, er_order M k n /\ eao_ordinal M k x.
Proof.
  intros Ha [Hmem|E].
  - destruct (eao_ordinal_member_index n a x Ha Hmem) as (k & Hkn & Hx).
    exists k. split; [|exact Hx]. destruct (ean_order_total M classic HM k n); assumption || contradiction.
  - exists n. split; [exact (ean_order_reflexive M classic HM n)|].
    exact (proj2 (eao_ordinal_value_proper M classic HM n x a E) Ha).
Qed.

End Interval.
Print Assumptions eao_enumeration_delta0.
Print Assumptions eao_trace_member_enumerate.
Print Assumptions eao_ordinal_members_exact.
Print Assumptions eao_ordinal_interval.
