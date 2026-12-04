(** Chronological soundness is a genuine original-EA bounded induction,
    indexed by the displayed formula.  The line count may be nonstandard. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeInduction EANativeOrder
  EANativeCodingSyntax EANativeFieldSemantics EANativeEvalTactics
  EABoundedStrongInduction.
Unset Implicit Arguments.

Definition ehn_line_invariant p := Imp (Not (le (Var 1) (Var 0)))
  (bounded_forall (Var 2)
    (Imp (field_formula (Var 4) (Var 5) (Var 1) (Var 0))
      (ren (up_ren (fun j => 5+j)) p))).

Lemma ehn_line_invariant_delta0 p : delta0b TEA p = true ->
  delta0b TEA (ehn_line_invariant p) = true.
Proof.
  intro Hp. apply delta0b_correct in Hp as [Hw Hb]. apply delta0b_correct. split.
  - unfold ehn_line_invariant. cbn [formula_wf].
    rewrite bounded_forall_language; [reflexivity|reflexivity|].
    cbn [formula_wf]. rewrite field_formula_language by reflexivity.
    now rewrite formula_wf_ren, Hw.
  - apply B_Imp; [apply B_Not, B_Rel2|]. apply bounded_forall_bounded, B_Imp;
      [apply field_formula_bounded|apply bounded_ren, Hb].
Qed.

Section Induction.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ehn_definable_proper P : ean_bounded_definable M P ->
  forall a b, er_equality M a b -> (P a <-> P b).
Proof.
  intros [p [rho [_ H]]] a b E. rewrite <- (H a), <- (H b).
  apply (er_formula_valuation_proper M A). intros [|j]; [exact E|apply er_eq_refl,A].
Qed.

Lemma ehn_line_invariant_denote p rho cap claims w n i :
  er_formula_denote M
    (er_extend M i (er_extend M n (er_extend M cap (er_extend M claims (er_extend M w rho)))))
    (ehn_line_invariant p) <->
  (~er_order M n i -> forall c, er_order M c cap -> ean_field M claims w i c ->
    er_formula_denote M (er_extend M c rho) p).
Proof.
  pose (tau := er_extend M i (er_extend M n
    (er_extend M cap (er_extend M claims (er_extend M w rho))))). fold tau.
  unfold ehn_line_invariant.
  change (((~er_formula_denote M tau (le (Var 1) (Var 0))) ->
    er_formula_denote M tau (bounded_forall (Var 2)
      (Imp (field_formula (Var 4) (Var 5) (Var 1) (Var 0))
        (ren (up_ren (fun j => 5+j)) p)))) <->
    (~er_order M n i -> forall c, er_order M c cap -> ean_field M claims w i c ->
      er_formula_denote M (er_extend M c rho) p)).
  rewrite (er_le_values M A tau (Var 1) (Var 0) n i ltac:(enc_eval A) ltac:(enc_eval A)),
    (enc_bounded_forall_denote M A tau (Var 2) _ cap ltac:(enc_eval A)).
  assert (E : forall c, er_formula_denote M (er_extend M c tau)
      (Imp (field_formula (Var 4) (Var 5) (Var 1) (Var 0))
        (ren (up_ren (fun j => 5+j)) p)) <->
      (ean_field M claims w i c -> er_formula_denote M (er_extend M c rho) p)).
  { intro c. change ((er_formula_denote M (er_extend M c tau)
        (field_formula (Var 4) (Var 5) (Var 1) (Var 0)) ->
      er_formula_denote M (er_extend M c tau) (ren (up_ren (fun j => 5+j)) p)) <->
      (ean_field M claims w i c -> er_formula_denote M (er_extend M c rho) p)).
    rewrite (ean_field_denote M classic A (er_extend M c tau) (Var 4) (Var 5)
      (Var 1) (Var 0) claims w i c ltac:(enc_eval A) ltac:(enc_eval A)
      ltac:(enc_eval A) ltac:(enc_eval A)), (er_formula_denote_ren M A).
    assert (F : er_formula_denote M
      (fun j => er_extend M c tau (up_ren (fun k => 5+k) j)) p <->
      er_formula_denote M (er_extend M c rho) p).
    { apply (er_formula_valuation_proper M A). intros [|j]; apply er_eq_refl,A. }
    now rewrite F. }
  setoid_rewrite E. reflexivity.
Qed.

Lemma ehn_lines_definable cap claims w n P : ean_bounded_definable M P ->
  ean_bounded_definable M (fun i => ~er_order M n i ->
    forall c, er_order M c cap -> ean_field M claims w i c -> P c).
Proof.
  intros [p [rho [Hp Hmeaning]]]. exists (ehn_line_invariant p),
    (er_extend M n (er_extend M cap (er_extend M claims (er_extend M w rho)))). split.
  - exact (ehn_line_invariant_delta0 p Hp).
  - intro i. rewrite ehn_line_invariant_denote. now setoid_rewrite Hmeaning.
Qed.

Theorem ehn_chronological_sound cap claims w n P : ean_bounded_definable M P ->
  (forall i, ~er_order M n i ->
    (forall j c, ~er_order M i j -> er_order M c cap -> ean_field M claims w j c -> P c) ->
    forall c, er_order M c cap -> ean_field M claims w i c -> P c) ->
  forall i, ~er_order M n i -> forall c, er_order M c cap -> ean_field M claims w i c -> P c.
Proof.
  intros HD Hstep. apply (ean_bounded_strong_induction M classic HM
    (fun i => ~er_order M n i -> forall c, er_order M c cap -> ean_field M claims w i c -> P c)).
  - exact (ehn_lines_definable cap claims w n P HD).
  - intros i IH Hi. apply (Hstep i Hi). intros j c Hj Hc F.
    apply (IH j Hj); [|exact Hc|exact F]. intro Hnj. apply Hi.
    apply (ean_order_transitive M classic HM n j i Hnj).
    destruct (ean_order_total M classic HM j i); tauto.
Qed.
End Induction.

Print Assumptions ehn_line_invariant_delta0.
Print Assumptions ehn_chronological_sound.
