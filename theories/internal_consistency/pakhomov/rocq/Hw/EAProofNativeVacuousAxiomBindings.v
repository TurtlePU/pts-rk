(** Native witnesses of the literal vacuous-quantifier axiom predicate.
    Source and renamed formula codes remain arbitrary EA model elements. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeCodingSyntax EANativeEvalTactics EAProofSyntaxPatterns
  EAProofSyntaxTransformTermInstances EAProofSyntaxTransformRenaming
  EAProofPredicateHilbertBindings EAProofPredicateQuantifierAxioms
  EAProofNativeAxiomBindings EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping
  EAProofNativeTransformFormulaGraph EAProofNativeTransformFormulaElimination.
Import ListNotations.
Unset Implicit Arguments.
Open Scope nat_scope.

Section Bindings.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eac_vacuous_native rho tag claim a code z :
  er_term_denote M rho tag a -> er_term_denote M rho claim code -> er_zero M z ->
  er_formula_denote M rho (eap_vacuous_axiom_formula tag claim) ->
  exists pv pr,
    eas_h_typed M false pv /\ eas_h_typed M false pr /\
    eant_formula_transform M eapt_rename_variable z z pv pr /\
    eas_pattern_values M eap_vacuous_tag_pattern (eapq_two pv pr) (fun _ => z) a /\
    eas_pattern_values M eap_vacuous_claim_pattern (eapq_two pv pr) (fun _ => z) code.
Proof.
  intros Ha Hcode Hz Hax.
  destruct (er_term_total M A rho (add tag claim)) as [bound Hbound].
  unfold eap_vacuous_axiom_formula in Hax.
  rewrite (ehn_exists_block M classic HM 2 rho (add tag claim) bound _ Hbound) in Hax.
  destruct Hax as [fields [_ Hax]].
  pose (tau := ehn_block_env M 2 fields rho). fold tau in Hax.
  assert (Hlocal : forall i, i < 2 -> er_term_denote M tau (Var i) (fields i)).
  { intros i Hi. cbn [er_term_denote]. unfold tau. rewrite ehn_block_local by exact Hi. apply er_eq_refl, A. }
  unfold eap_vacuous_matrix in Hax. rewrite !(er_and_denote M classic) in Hax.
  destruct Hax as [Hren [Htag Hclaim]]. unfold eapt_ren_formula in Hren.
  apply (proj1 (eant_formula_transform_denote M classic HM tau eapt_rename_variable
    zero zero (Var 1) (Var 0) z z (fields 1) (fields 0)
    Hz Hz (Hlocal 1 ltac:(auto)) (Hlocal 0 ltac:(auto)))) in Hren.
  exists (fields 1),(fields 0).
  split; [exact (proj1 (eant_formula_transform_diagram M classic HM eapt_rename_variable z z
    (fields 1) (fields 0) Hren))|].
  split; [exact (eant_rename_formula_preserves_h M classic HM z z (fields 1) (fields 0) Hren)|].
  split; [exact Hren|].
  assert (Htwo : forall i, er_term_denote M tau (eapq_two (Var 1) (Var 0) i)
    (eapq_two (fields 1) (fields 0) i)).
  { intros [|i]; apply Hlocal; auto. }
  split.
  - exact (proj1 (eas_pattern_values_denote M classic HM tau eap_vacuous_tag_pattern
      (eapq_two (Var 1) (Var 0)) (fun _ => zero) (eapq_two (fields 1) (fields 0)) (fun _ => z)
      (eph_lift 2 tag) a Htwo ltac:(intro; exact Hz)
      (proj2 (ehn_block_lift M HM rho 2 fields tag a) Ha)) Htag).
  - exact (proj1 (eas_pattern_values_denote M classic HM tau eap_vacuous_claim_pattern
      (eapq_two (Var 1) (Var 0)) (fun _ => zero) (eapq_two (fields 1) (fields 0)) (fun _ => z)
      (eph_lift 2 claim) code Htwo ltac:(intro; exact Hz)
      (proj2 (ehn_block_lift M HM rho 2 fields claim code) Hcode)) Hclaim).
Qed.

End Bindings.
Print Assumptions eac_vacuous_native.
