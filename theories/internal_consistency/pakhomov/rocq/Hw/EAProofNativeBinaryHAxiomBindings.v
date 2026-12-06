(** Exact native witnesses for the Extensionality and hierarchy axiom
    branches.  The four term codes remain arbitrary model elements. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs EARelationalSemantics EARelationalModelLaws
  EANativeCodingSyntax EANativeEvalTactics EAProofSyntaxPatterns
  EAProofPredicateHilbertBindings EAProofPredicateBinaryHAxioms
  EAProofNativeAxiomBindings EAProofNativeSyntaxFork EAProofNativeSyntaxPatterns
  EAProofNativeSyntaxTyping EAProofNativeTransformGraph EAProofNativeTransformElimination.
Import ListNotations.
Unset Implicit Arguments.

Section NativeBindings.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eac_binary_h_native rho kind tag claim a code z unit amount :
  er_term_denote M rho tag a -> er_term_denote M rho claim code -> er_zero M z ->
  er_term_denote M rho one unit -> er_term_denote M rho (eap_binary_h_amount kind) amount ->
  er_formula_denote M rho (eap_binary_h_axiom_formula kind tag claim) ->
  exists t u tr ur,
    eas_h_typed M true t /\ eas_h_typed M true u /\
    eas_h_typed M true tr /\ eas_h_typed M true ur /\
    eant_lift_graph M unit t tr /\ eant_lift_graph M amount u ur /\
    eas_pattern_values M (eap_binary_h_tag_pattern kind) (eap_four t u tr ur) (fun _ => z) a /\
    eas_pattern_values M (eap_binary_h_claim_pattern kind) (eap_four t u tr ur) (fun _ => z) code.
Proof.
  intros Ha Hcode Hz Hunit Hamount Hax.
  destruct (er_term_total M A rho (add tag claim)) as [bound Hbound].
  unfold eap_binary_h_axiom_formula in Hax.
  rewrite (ehn_exists_block M classic HM 4 rho (add tag claim) bound _ Hbound) in Hax.
  destruct Hax as [fields [_ Hax]].
  pose (tau := ehn_block_env M 4 fields rho). fold tau in Hax.
  assert (Hlocal : forall i, (i < 4)%nat -> er_term_denote M tau (Var i) (fields i)).
  { intros i Hi. cbn [er_term_denote]. unfold tau. rewrite ehn_block_local by exact Hi. apply er_eq_refl, A. }
  assert (Hunit' : er_term_denote M tau one unit).
  { exact (proj1 (eas_closed_term_valuation M one eq_refl rho tau unit) Hunit). }
  assert (Hamount' : er_term_denote M tau (eap_binary_h_amount kind) amount).
  { exact (proj1 (eas_closed_term_valuation M (eap_binary_h_amount kind)
      ltac:(destruct kind; reflexivity) rho tau amount) Hamount). }
  unfold eap_binary_h_matrix in Hax. rewrite !(er_and_denote M classic) in Hax.
  destruct Hax as [Ht [Hu [Htr [Hur [Htag Hclaim]]]]].
  apply (proj1 (eas_h_typed_denote M classic HM tau true (Var 3) (fields 3) (Hlocal 3 ltac:(auto)))) in Ht.
  apply (proj1 (eas_h_typed_denote M classic HM tau true (Var 2) (fields 2) (Hlocal 2 ltac:(auto)))) in Hu.
  apply (proj1 (eant_lift_graph_denote M classic HM tau one (Var 3) (Var 1) unit (fields 3) (fields 1)
    Hunit' (Hlocal 3 ltac:(auto)) (Hlocal 1 ltac:(auto)))) in Htr.
  apply (proj1 (eant_lift_graph_denote M classic HM tau (eap_binary_h_amount kind) (Var 2) (Var 0)
    amount (fields 2) (fields 0) Hamount' (Hlocal 2 ltac:(auto)) (Hlocal 0 ltac:(auto)))) in Hur.
  exists (fields 3),(fields 2),(fields 1),(fields 0).
  split; [exact Ht|]. split; [exact Hu|].
  split; [exact (eant_lift_preserves_h M classic HM unit (fields 3) (fields 1) Ht Htr)|].
  split; [exact (eant_lift_preserves_h M classic HM amount (fields 2) (fields 0) Hu Hur)|].
  split; [exact Htr|]. split; [exact Hur|].
  assert (Hfour : forall i, er_term_denote M tau (eap_four (Var 3) (Var 2) (Var 1) (Var 0) i)
    (eap_four (fields 3) (fields 2) (fields 1) (fields 0) i)).
  { intros [|[|[|i]]]; apply Hlocal; auto. }
  split.
  - exact (proj1 (eas_pattern_values_denote M classic HM tau (eap_binary_h_tag_pattern kind)
      (eap_four (Var 3) (Var 2) (Var 1) (Var 0)) (fun _ => zero)
      (eap_four (fields 3) (fields 2) (fields 1) (fields 0)) (fun _ => z) (eph_lift 4 tag) a
      Hfour ltac:(intro; exact Hz) (proj2 (ehn_block_lift M HM rho 4 fields tag a) Ha)) Htag).
  - exact (proj1 (eas_pattern_values_denote M classic HM tau (eap_binary_h_claim_pattern kind)
      (eap_four (Var 3) (Var 2) (Var 1) (Var 0)) (fun _ => zero)
      (eap_four (fields 3) (fields 2) (fields 1) (fields 0)) (fun _ => z) (eph_lift 4 claim) code
      Hfour ltac:(intro; exact Hz) (proj2 (ehn_block_lift M HM rho 4 fields claim code) Hcode)) Hclaim).
Qed.

End NativeBindings.
Print Assumptions eac_binary_h_native.
