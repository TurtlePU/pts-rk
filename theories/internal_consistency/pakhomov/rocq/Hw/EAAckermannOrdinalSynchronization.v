(** Synchronizing a coded syntax trace with an ordinal-value trace.  The
    transfer relation is an actual Delta0 formula with two state slots,
    and the induction ranges over arbitrary values of the original model. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeInduction EANativeOrder
  EANativeCodingSyntax EANativeFieldSemantics EANativeFields EANativeEvalTactics
  EANativeRelationTrace EABoundedReverseInduction EAAckermannNumerals
  EAAckermannOrdinalSemantics EAAckermannOrdinalTrace.
Unset Implicit Arguments.

Definition eans_fields M rho R c w d v i := forall x a,
  ean_field M c w i x -> ean_field M d v i a -> enrt_relation M rho R x a.
Definition eans_predicate R := bounded_forall (Var 1)
  (bounded_forall (Var 4)
    (Imp (field_formula (Var 3) (Var 4) (Var 2) (Var 1))
      (Imp (field_formula (Var 5) (Var 6) (Var 2) (Var 0))
        (ren (up_ren (up_ren (fun i => 5+i))) R)))).

Lemma eans_predicate_delta0 R : delta0b TEA R = true -> delta0b TEA (eans_predicate R) = true.
Proof.
  intro HR. apply delta0b_correct in HR as [WR BR]. apply delta0b_correct. split.
  - apply bounded_forall_language; [reflexivity|]. apply bounded_forall_language; [reflexivity|].
    apply andb_true_iff. split; [apply field_formula_language; reflexivity|].
    apply andb_true_iff. split; [apply field_formula_language; reflexivity|].
    now rewrite formula_wf_ren.
  - apply bounded_forall_bounded, bounded_forall_bounded, B_Imp; [apply field_formula_bounded|].
    apply B_Imp; [apply field_formula_bounded|now apply bounded_ren].
Qed.

Section Synchronization.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eans_predicate_denote R rho c w d v i :
  er_formula_denote M
    (er_extend M i (er_extend M c (er_extend M w (er_extend M d (er_extend M v rho)))))
    (eans_predicate R) <-> eans_fields M rho R c w d v i.
Proof.
  pose (tau := er_extend M i (er_extend M c (er_extend M w (er_extend M d (er_extend M v rho))))).
  fold tau. unfold eans_predicate.
  rewrite (enc_bounded_forall_denote M A tau (Var 1) _ c ltac:(enc_eval A)).
  assert (E : forall x, er_formula_denote M (er_extend M x tau)
      (bounded_forall (Var 4)
        (Imp (field_formula (Var 3) (Var 4) (Var 2) (Var 1))
          (Imp (field_formula (Var 5) (Var 6) (Var 2) (Var 0))
            (ren (up_ren (up_ren (fun i => 5+i))) R)))) <->
      forall a, er_order M a d -> ean_field M c w i x -> ean_field M d v i a ->
        enrt_relation M rho R x a).
  { intro x. rewrite (enc_bounded_forall_denote M A (er_extend M x tau) (Var 4) _ d ltac:(enc_eval A)).
    assert (F : forall a, er_formula_denote M (er_extend M a (er_extend M x tau))
        (Imp (field_formula (Var 3) (Var 4) (Var 2) (Var 1))
          (Imp (field_formula (Var 5) (Var 6) (Var 2) (Var 0))
            (ren (up_ren (up_ren (fun i => 5+i))) R))) <->
        (ean_field M c w i x -> ean_field M d v i a -> enrt_relation M rho R x a)).
    { intro a. change ((er_formula_denote M (er_extend M a (er_extend M x tau))
          (field_formula (Var 3) (Var 4) (Var 2) (Var 1)) ->
        er_formula_denote M (er_extend M a (er_extend M x tau))
          (field_formula (Var 5) (Var 6) (Var 2) (Var 0)) ->
        er_formula_denote M (er_extend M a (er_extend M x tau))
          (ren (up_ren (up_ren (fun i => 5+i))) R)) <->
        (ean_field M c w i x -> ean_field M d v i a -> enrt_relation M rho R x a)).
      rewrite (ean_field_denote M classic A (er_extend M a (er_extend M x tau))
        (Var 3) (Var 4) (Var 2) (Var 1) c w i x
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
        (ean_field_denote M classic A (er_extend M a (er_extend M x tau))
        (Var 5) (Var 6) (Var 2) (Var 0) d v i a
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
      assert (G : er_formula_denote M (er_extend M a (er_extend M x tau))
          (ren (up_ren (up_ren (fun i => 5+i))) R) <-> enrt_relation M rho R x a).
      { rewrite (er_formula_denote_ren M A). apply er_formula_valuation_proper; [exact A|].
        intros [|[|j]]; apply er_eq_refl, A. }
      now rewrite G. }
    setoid_rewrite F. reflexivity. }
  setoid_rewrite E. split.
  - intros H x a Hx Ha. exact (H x (ean_field_bound M classic HM c w i x Hx)
      a (ean_field_bound M classic HM d v i a Ha) Hx Ha).
  - intros H x _ a _ Hx Ha. exact (H x a Hx Ha).
Qed.

Lemma eans_fields_definable R rho c w d v : delta0b TEA R = true ->
  ean_bounded_definable M (eans_fields M rho R c w d v).
Proof.
  intro HR. exists (eans_predicate R),
    (er_extend M c (er_extend M w (er_extend M d (er_extend M v rho)))).
  split; [now apply eans_predicate_delta0|]. intro i. apply eans_predicate_denote.
Qed.

Theorem eans_trace_synchronize R rho S tau c w n initial B d v C :
  delta0b TEA R = true -> enrt_trace M tau S c w n initial B -> eao_trace M d v n C ->
  (forall z, er_zero M z -> enrt_relation M rho R initial z) ->
  (forall x y a b, enrt_relation M tau S x y -> eaa_set_successor M a b ->
    enrt_relation M rho R x a -> enrt_relation M rho R y b) ->
  forall i, er_order M i n -> eans_fields M rho R c w d v i.
Proof.
  intros HR (z & sn & Hz & Hsn & Hcap & Hlast & Hhead & Hedges)
    (zz & ssn & Hzz & Hssn & Hcap' & Hlast' & Hhead' & Hedges') Hbase Hstep.
  apply (ean_bounded_reverse_induction M classic HM (eans_fields M rho R c w d v) n).
  - now apply eans_fields_definable.
  - intros x a Hx Ha. apply (proj2 (enrt_relation_proper M HM rho R x initial a zz
      (ean_field_unique M classic HM c w n x initial Hx Hlast)
      (ean_field_unique M classic HM d v n a zz Ha Hlast'))). now apply Hbase.
  - intros i si Hi Hsi Hsin IH x a Hx Ha.
    destruct (Hedges i si Hi Hsi Hsin) as (u & y & Hu & Hy & Hfu & Hfy & HS).
    destruct (Hedges' i si Hi Hsi Hsin) as (b & q & Hb & Hq & Hfb & Hfq & Hsucc).
    apply (proj2 (enrt_relation_proper M HM rho R x y a q
      (ean_field_unique M classic HM c w i x y Hx Hfy)
      (ean_field_unique M classic HM d v i a q Ha Hfq))).
    exact (Hstep u y b q HS Hsucc (IH u b Hfu Hfb)).
Qed.

End Synchronization.

Print Assumptions eans_predicate_delta0.
Print Assumptions eans_fields_definable.
Print Assumptions eans_trace_synchronize.
