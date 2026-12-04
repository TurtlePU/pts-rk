(** Native size bounds for fixed typed-syntax contexts.  Context holes denote
    arbitrary model codes, not externally decoded Rocq terms or formulas. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeCodingSyntax EANativeEvalTactics EAProofSyntaxPatterns
  EAProofNativeWordsFork.
Unset Implicit Arguments.

Inductive eaw_code_occurs (i : nat) : eap_pattern -> Prop :=
| EAWCodeHere : eaw_code_occurs i (EAPCode i)
| EAWCodeLeft p q : eaw_code_occurs i p -> eaw_code_occurs i (EAPFork p q)
| EAWCodeRight p q : eaw_code_occurs i q -> eaw_code_occurs i (EAPFork p q).

Section NativePatterns.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eaw_pattern_fork_parts rho p q codes naturals out c :
  er_term_denote M rho out c ->
  er_formula_denote M rho (eap_pattern_formula (EAPFork p q) codes naturals out) ->
  exists a b, ~er_order M c a /\ ~er_order M c b /\
    er_formula_denote M (er_extend M b (er_extend M a rho))
      (eap_pattern_formula p (eap_lift_slots codes) (eap_lift_slots naturals) (Var 1)) /\
    er_formula_denote M (er_extend M b (er_extend M a rho))
      (eap_pattern_formula q (eap_lift_slots codes) (eap_lift_slots naturals) (Var 0)).
Proof.
  intros Hc. cbn [eap_pattern_formula].
  rewrite (enc_bounded_exists_denote M classic A rho out _ c Hc).
  intros [a [Ha H]].
  rewrite (enc_bounded_exists_denote M classic A (er_extend M a rho) (ren_term S out) _ c
    ltac:(enc_eval A)) in H.
  destruct H as [b [Hb H]]. apply (er_and_denote M classic) in H as [Hfork H].
  apply (er_and_denote M classic) in H as [Hp Hq].
  destruct (eaw_fork_decreases M classic HM (er_extend M b (er_extend M a rho))
    (Var 1) (Var 0) (ren_term S (ren_term S out)) a b c
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) Hfork) as [Hca Hcb].
  exists a,b. auto.
Qed.

Theorem eaw_pattern_code_bound i p : eaw_code_occurs i p ->
  forall rho codes naturals out c v,
    er_term_denote M rho out c -> er_term_denote M rho (codes i) v ->
    er_formula_denote M rho (eap_pattern_formula p codes naturals out) -> er_order M v c.
Proof.
  intro Hpath. induction Hpath as [|p q Hp IH|p q Hq IH];
    intros rho codes naturals out c v Hc Hv H.
  - cbn [eap_pattern_formula] in H.
    apply (proj1 (er_eq_values M A rho out (codes i) c v Hc Hv)) in H.
    exact (proj2 (er_order_proper M A v v c v (er_eq_refl M A v) H)
      (ean_order_reflexive M classic HM v)).
  - destruct (eaw_pattern_fork_parts rho p q codes naturals out c Hc H)
      as (a & b & Hca & Hcb & Hleft & Hright).
    assert (Hva : er_order M v a).
    { apply (IH (er_extend M b (er_extend M a rho)) (eap_lift_slots codes)
        (eap_lift_slots naturals) (Var 1) a v); [enc_eval A| |exact Hleft].
      unfold eap_lift_slots. enc_eval A. }
    apply (ean_order_transitive M classic HM v a c Hva).
    destruct (ean_order_total M classic HM a c); tauto.
  - destruct (eaw_pattern_fork_parts rho p q codes naturals out c Hc H)
      as (a & b & Hca & Hcb & Hleft & Hright).
    assert (Hvb : er_order M v b).
    { apply (IH (er_extend M b (er_extend M a rho)) (eap_lift_slots codes)
        (eap_lift_slots naturals) (Var 0) b v); [enc_eval A| |exact Hright].
      unfold eap_lift_slots. enc_eval A. }
    apply (ean_order_transitive M classic HM v b c Hvb).
    destruct (ean_order_total M classic HM b c); tauto.
Qed.

Theorem eaw_pattern_code_strict i p q : eaw_code_occurs i p \/ eaw_code_occurs i q ->
  forall rho codes naturals out c v,
    er_term_denote M rho out c -> er_term_denote M rho (codes i) v ->
    er_formula_denote M rho (eap_pattern_formula (EAPFork p q) codes naturals out) ->
    ~er_order M c v.
Proof.
  intros Hpath rho codes naturals out c v Hc Hv H.
  destruct (eaw_pattern_fork_parts rho p q codes naturals out c Hc H)
    as (a & b & Hca & Hcb & Hleft & Hright).
  destruct Hpath as [Hp|Hq]; intro Hcv.
  - apply Hca. apply (ean_order_transitive M classic HM c v a Hcv).
    apply (eaw_pattern_code_bound i p Hp (er_extend M b (er_extend M a rho))
      (eap_lift_slots codes) (eap_lift_slots naturals) (Var 1) a v);
      [enc_eval A|unfold eap_lift_slots; enc_eval A|exact Hleft].
  - apply Hcb. apply (ean_order_transitive M classic HM c v b Hcv).
    apply (eaw_pattern_code_bound i q Hq (er_extend M b (er_extend M a rho))
      (eap_lift_slots codes) (eap_lift_slots naturals) (Var 0) b v);
      [enc_eval A|unfold eap_lift_slots; enc_eval A|exact Hright].
Qed.

End NativePatterns.
Print Assumptions eaw_pattern_code_bound.
Print Assumptions eaw_pattern_code_strict.
