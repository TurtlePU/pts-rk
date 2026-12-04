(** Exact native instantiation witnesses. The replacement code has the
    frozen raw-term guard, while only source and resulting formulas are H. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeCodingSyntax EANativeEvalTactics EAProofSyntaxPatterns EAProofSyntaxTransformSubstitution
  EAProofPredicateHilbertBindings EAProofPredicateQuantifierAxioms
  EAProofNativeAxiomBindings EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping
  EAProofNativeTransformFormulaGraph.
Import ListNotations.
Unset Implicit Arguments.

Section Bindings.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eac_instantiate_native rho tag claim a code z :
  er_term_denote M rho tag a -> er_term_denote M rho claim code -> er_zero M z ->
  er_formula_denote M rho (eap_instantiate_axiom_formula tag claim) ->
  exists pv tv ps,
    eas_h_typed M false pv /\ eas_h_typed M false ps /\
    eant_formula_transform M eapt_subst_variable tv z pv ps /\
    eas_pattern_values M eap_instantiate_tag_pattern (eapq_three pv tv ps) (fun _ => z) a /\
    eas_pattern_values M eap_instantiate_claim_pattern (eapq_three pv tv ps) (fun _ => z) code.
Proof.
  intros Ha Hcode Hz Hax.
  destruct (er_term_total M A rho (add tag claim)) as [bound Hbound].
  unfold eap_instantiate_axiom_formula in Hax.
  rewrite (ehn_exists_block M classic HM 3 rho (add tag claim) bound _ Hbound) in Hax.
  destruct Hax as [fields [_ Hax]].
  pose (tau := ehn_block_env M 3 fields rho). fold tau in Hax.
  assert (Hlocal : forall i, (i < 3)%nat -> er_term_denote M tau (Var i) (fields i)).
  { intros i Hi. cbn [er_term_denote]. unfold tau. rewrite ehn_block_local by exact Hi. apply er_eq_refl, A. }
  unfold eap_instantiate_matrix in Hax. rewrite !(er_and_denote M classic) in Hax.
  destruct Hax as [Hsubst [Hresult [Htag Hclaim]]].
  unfold eapt_subst0_formula in Hsubst. apply (er_and_denote M classic) in Hsubst as [_ Hsubst].
  apply (proj1 (eant_formula_transform_denote M classic HM tau eapt_subst_variable
    (Var 1) zero (Var 2) (Var 0) (fields 1) z (fields 2) (fields 0)
    (Hlocal 1 ltac:(auto)) Hz (Hlocal 2 ltac:(auto)) (Hlocal 0 ltac:(auto)))) in Hsubst.
  apply (proj1 (eas_h_typed_denote M classic HM tau false (Var 0) (fields 0) (Hlocal 0 ltac:(auto)))) in Hresult.
  exists (fields 2),(fields 1),(fields 0).
  split; [exact (proj1 (eant_formula_transform_diagram M classic HM eapt_subst_variable
    (fields 1) z (fields 2) (fields 0) Hsubst))|].
  split; [exact Hresult|]. split; [exact Hsubst|].
  assert (Hthree : forall i, er_term_denote M tau (eapq_three (Var 2) (Var 1) (Var 0) i)
    (eapq_three (fields 2) (fields 1) (fields 0) i)).
  { intros [|[|i]]; apply Hlocal; auto. }
  split.
  - exact (proj1 (eas_pattern_values_denote M classic HM tau eap_instantiate_tag_pattern
      (eapq_three (Var 2) (Var 1) (Var 0)) (fun _ => zero)
      (eapq_three (fields 2) (fields 1) (fields 0)) (fun _ => z) (eph_lift 3 tag) a
      Hthree ltac:(intro; exact Hz) (proj2 (ehn_block_lift M HM rho 3 fields tag a) Ha)) Htag).
  - exact (proj1 (eas_pattern_values_denote M classic HM tau eap_instantiate_claim_pattern
      (eapq_three (Var 2) (Var 1) (Var 0)) (fun _ => zero)
      (eapq_three (fields 2) (fields 1) (fields 0)) (fun _ => z) (eph_lift 3 claim) code
      Hthree ltac:(intro; exact Hz) (proj2 (ehn_block_lift M HM rho 3 fields claim code) Hcode)) Hclaim).
Qed.

End Bindings.
Print Assumptions eac_instantiate_native.
