(** Native witnesses of the exact HNumeral axiom branch.  The frozen
    numeral trace and existential-claim context remain literal formulas;
    the native index and formula-code bounds are retained. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories BinaryCodec ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EANativeDivision EANativeOrder EAProofSyntaxPatterns EAProofSyntaxHConstructors
  EAProofPredicateHilbertBindings EAProofPredicateNumeral EAProofPredicateNumeralGuards
  EAProofPredicateNumeralAxiom EAProofNativeHilbertBindings EAProofNativePatterns
  EAProofNativeSyntaxPatterns EAProofNativeNumeralBounds.
Import ListNotations.
Unset Implicit Arguments.

Definition eann_numeral_graph M n code := er_formula_denote M (enc_values M [code;n])
  (eap_numeral_formula (Var 1) (Var 0)).

Section NativeNumeralWitnesses.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eann_two_slot p rho tau : scoped 2 p = true ->
  er_equality M (rho 0) (tau 0) -> er_equality M (rho 1) (tau 1) ->
  (er_formula_denote M rho p <-> er_formula_denote M tau p).
Proof.
  intros Hp E0 E1. pose (f := fun i => match i with O => O | S _ => 1 end).
  assert (Hr : ren f p = p).
  { rewrite ren_as_subst. transitivity (subst Var p); [|apply subst_id].
    apply (subst_ext_scoped 2); [|exact Hp]. intros [|[|i]] Hi; reflexivity || lia. }
  rewrite <- Hr, !(er_formula_denote_ren M A).
  apply (er_formula_valuation_proper M A). intros [|i]; assumption.
Qed.

Lemma eann_numeral_two_values rho n code :
  er_equality M (rho 1) n -> er_equality M (rho 0) code ->
  (er_formula_denote M rho (eap_numeral_formula (Var 1) (Var 0)) <-> eann_numeral_graph M n code).
Proof.
  intros Hn Hcode. apply eann_two_slot.
  - apply eap_numeral_scoped; reflexivity.
  - exact Hcode.
  - exact Hn.
Qed.

Lemma eann_hnum_claim_bound rho td tc d claim :
  er_term_denote M rho td d -> er_term_denote M rho tc claim ->
  er_formula_denote M rho (eap_hnum_ex_formula td tc) -> er_order M d claim.
Proof.
  intros Hd Hclaim H. unfold eap_hnum_ex_formula, eap_unary_formula in H.
  apply (eaw_pattern_code_bound M classic HM 0 eap_hnum_ex_pattern
    ltac:(do 3 apply EAWCodeRight; apply EAWCodeHere)
    rho (fun _ => td) (fun _ => zero) tc claim d Hclaim Hd H).
Qed.

Theorem eann_hnum_axiom_witnesses rho ta tc tag claim :
  er_term_denote M rho ta tag -> er_term_denote M rho tc claim ->
  er_formula_denote M rho (eap_hnum_axiom_formula ta tc) ->
  exists n d sum,
    er_addition M tag claim sum /\ er_order M n sum /\ er_order M d sum /\
    er_order M d claim /\ eann_numeral_graph M n d /\
    er_formula_denote M (er_extend M d (er_extend M n rho))
      (eap_hnum_tag_formula (Var 1) (eph_lift 2 ta)) /\
    eas_unary_graph M eap_hnum_ex_pattern d claim.
Proof.
  intros Htag Hclaim H. destruct (er_binary_total M A 0 tag claim) as [sum Hsum].
  unfold eap_hnum_axiom_formula in H.
  apply (proj1 (ehn_exists_denote M classic A 2 rho (add ta tc) sum _ ltac:(enc_eval A))) in H.
  cbn [ehn_witnesses] in H. destruct H as (n & Hn & d & Hd & H).
  unfold eap_hnum_matrix in H. rewrite !(er_and_denote M classic) in H.
  destruct H as (Hnum & Htaggraph & Hex).
  pose (tau := er_extend M d (er_extend M n rho)). fold tau in Hnum, Htaggraph, Hex.
  exists n,d,sum. split; [exact Hsum|]. split; [exact Hn|]. split; [exact Hd|].
  split.
  - exact (eann_hnum_claim_bound tau (Var 0) (eph_lift 2 tc) d claim
      ltac:(unfold tau; ehn_eval A) ltac:(unfold tau; ehn_eval A) Hex).
  - split.
    + exact (proj1 (eann_numeral_two_values tau n d (er_eq_refl M A n) (er_eq_refl M A d)) Hnum).
    + split; [exact Htaggraph|].
      exact (proj1 (eas_unary_graph_denote M classic HM tau eap_hnum_ex_pattern
        (Var 0) (eph_lift 2 tc) d claim ltac:(unfold tau; ehn_eval A) ltac:(unfold tau; ehn_eval A)) Hex).
Qed.

Theorem eann_hnum_axiom_below_half rho ta tc tag claim cap height :
  er_term_denote M rho ta tag -> er_term_denote M rho tc claim -> er_order M tag cap ->
  ean_half_relation M cap height -> er_formula_denote M rho (eap_hnum_axiom_formula ta tc) ->
  exists n d, ~er_order M height n /\ er_order M d claim /\
    eann_numeral_graph M n d /\ eas_unary_graph M eap_hnum_ex_pattern d claim.
Proof.
  intros Htag Hclaim Hcap Hhalf H.
  destruct (eann_hnum_axiom_witnesses rho ta tc tag claim Htag Hclaim H)
    as (n & d & sum & Hsum & Hn & Hd & Hdc & Hnum & Htg & Hex).
  exists n,d. split; [|auto].
  exact (eann_hnum_below_half M classic HM (er_extend M d (er_extend M n rho))
    (Var 1) (eph_lift 2 ta) n tag cap height ltac:(ehn_eval A) ltac:(ehn_eval A) Hcap Hhalf Htg).
Qed.

End NativeNumeralWitnesses.
Print Assumptions eann_hnum_axiom_witnesses.
Print Assumptions eann_hnum_axiom_below_half.
