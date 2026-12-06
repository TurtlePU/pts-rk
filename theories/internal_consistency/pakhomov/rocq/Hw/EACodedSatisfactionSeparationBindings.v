(** Native witnesses of the unchanged HSep axiom predicate.  The original
    and transformed term/formula codes remain arbitrary model elements. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs EARelationalSemantics EARelationalModelLaws
  EANativeCodingSyntax EANativeEvalTactics EAProofSyntaxPatterns EAProofSyntaxTransformTermInstances
  EAProofSyntaxTransformRenaming EAProofPredicateHilbertBindings EAProofPredicateBinaryHAxioms
  EAProofPredicateSeparationAxiom EAProofNativeAxiomBindings EAProofNativeSyntaxFork
  EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping EAProofNativeTransformGraph
  EAProofNativeTransformElimination EAProofNativeTransformFormulaGraph EAProofNativeTransformFormulaElimination.
Import ListNotations.
Unset Implicit Arguments.
Open Scope nat_scope.

Section Bindings.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem ecs_sep_native rho tag claim a code z unit two :
  er_term_denote M rho tag a -> er_term_denote M rho claim code -> er_zero M z ->
  er_term_denote M rho one unit -> er_term_denote M rho (succ one) two ->
  er_formula_denote M rho (eap_sep_axiom_formula tag claim) ->
  exists av pv ar pr,
    eas_h_typed M true av /\ eas_h_typed M false pv /\
    eas_h_typed M true ar /\ eas_h_typed M false pr /\
    eant_lift_graph M two av ar /\ eant_formula_transform M eapt_rename_variable z unit pv pr /\
    eas_pattern_values M eap_sep_tag_pattern (eap_four av pv ar pr) (fun _ => z) a /\
    eas_pattern_values M eap_sep_claim_pattern (eap_four av pv ar pr) (fun _ => z) code.
Proof.
  intros Ha Hcode Hz Hunit Htwo Hax.
  destruct (er_term_total M A rho (add tag claim)) as [bound Hbound].
  unfold eap_sep_axiom_formula in Hax.
  rewrite (ehn_exists_block M classic HM 4 rho (add tag claim) bound _ Hbound) in Hax.
  destruct Hax as [fields [_ Hax]].
  pose (tau := ehn_block_env M 4 fields rho). fold tau in Hax.
  assert (Hlocal : forall i, i < 4 -> er_term_denote M tau (Var i) (fields i)).
  { intros i Hi. cbn [er_term_denote]. unfold tau. rewrite ehn_block_local by exact Hi. apply er_eq_refl, A. }
  assert (Hunit' : er_term_denote M tau one unit).
  { exact (proj1 (eas_closed_term_valuation M one eq_refl rho tau unit) Hunit). }
  assert (Htwo' : er_term_denote M tau (succ one) two).
  { exact (proj1 (eas_closed_term_valuation M (succ one) eq_refl rho tau two) Htwo). }
  unfold eap_sep_matrix in Hax. rewrite !(er_and_denote M classic) in Hax.
  destruct Hax as [Ht [Hren [Hlift [Htag Hclaim]]]].
  apply (proj1 (eas_h_typed_denote M classic HM tau true (Var 3) (fields 3) (Hlocal 3 ltac:(auto)))) in Ht.
  unfold eapt_ren_formula in Hren.
  apply (proj1 (eant_formula_transform_denote M classic HM tau eapt_rename_variable zero one (Var 2) (Var 0)
    z unit (fields 2) (fields 0) Hz Hunit' (Hlocal 2 ltac:(auto)) (Hlocal 0 ltac:(auto)))) in Hren.
  apply (proj1 (eant_lift_graph_denote M classic HM tau (succ one) (Var 3) (Var 1) two (fields 3) (fields 1)
    Htwo' (Hlocal 3 ltac:(auto)) (Hlocal 1 ltac:(auto)))) in Hlift.
  exists (fields 3),(fields 2),(fields 1),(fields 0).
  split; [exact Ht|].
  split; [exact (proj1 (eant_formula_transform_diagram M classic HM eapt_rename_variable z unit (fields 2) (fields 0) Hren))|].
  split; [exact (eant_lift_preserves_h M classic HM two (fields 3) (fields 1) Ht Hlift)|].
  split; [exact (eant_rename_formula_preserves_h M classic HM z unit (fields 2) (fields 0) Hren)|].
  split; [exact Hlift|]. split; [exact Hren|].
  assert (Hfour : forall i, er_term_denote M tau (eap_four (Var 3) (Var 2) (Var 1) (Var 0) i)
    (eap_four (fields 3) (fields 2) (fields 1) (fields 0) i)).
  { intros [|[|[|i]]]; apply Hlocal; auto. }
  split.
  - exact (proj1 (eas_pattern_values_denote M classic HM tau eap_sep_tag_pattern
      (eap_four (Var 3) (Var 2) (Var 1) (Var 0)) (fun _ => zero)
      (eap_four (fields 3) (fields 2) (fields 1) (fields 0)) (fun _ => z) (eph_lift 4 tag) a
      Hfour ltac:(intro; exact Hz) (proj2 (ehn_block_lift M HM rho 4 fields tag a) Ha)) Htag).
  - exact (proj1 (eas_pattern_values_denote M classic HM tau eap_sep_claim_pattern
      (eap_four (Var 3) (Var 2) (Var 1) (Var 0)) (fun _ => zero)
      (eap_four (fields 3) (fields 2) (fields 1) (fields 0)) (fun _ => z) (eph_lift 4 claim) code
      Hfour ltac:(intro; exact Hz) (proj2 (ehn_block_lift M HM rho 4 fields claim code) Hcode)) Hclaim).
Qed.

End Bindings.
Print Assumptions ecs_sep_native.
