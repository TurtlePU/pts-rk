(** Elimination of literal formula-transform tables at arbitrary model codes.
    The induction invariant is an explicitly supplied original-EA Delta0
    formula, with depth, source and target as its three varying values. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeCodingAlgebra EANativeCodingSyntax EANativeEvalTactics
  EABoundedStrongInduction EAProofSyntaxH EAProofSyntaxHConstructors
  EAProofSyntaxTransformTermInstances EAProofSyntaxTransformSubstitution
  EAProofNativePatterns EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping
  EAProofNativeTransformValues EAProofNativeTransformGraph EAProofNativeTransformVariable
  EAProofNativeTransformFormula EAProofNativeTransformFormulaGraph
  EAProofNativeTransformFormulaViews EAProofNativeTransformElimination
  EAProofNativeFormulaTransformInduction.
Import ListNotations.
Unset Implicit Arguments.

Section FormulaElimination.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eant_formula_table_eliminate R r C table
    (Q : er_carrier M -> er_carrier M -> er_carrier M -> Prop) :
  (exists q rhoQ, delta0b TEA q = true /\ forall d x y,
    er_formula_denote M (er_extend M y (er_extend M x (er_extend M d rhoQ))) q <-> Q d x y) ->
  eant_formula_closed M R r table C ->
  (forall d a b u v x y, eas_h_typed M true a -> eas_h_typed M true u ->
    eas_binary_graph M eap_eq_pattern a u x -> eas_binary_graph M eap_eq_pattern b v y ->
    eant_term_transform M R r d a b -> eant_term_transform M R r d u v -> Q d x y) ->
  (forall d a b u v x y, eas_h_typed M true a -> eas_h_typed M true u ->
    eas_binary_graph M eap_mem_pattern a u x -> eas_binary_graph M eap_mem_pattern b v y ->
    eant_term_transform M R r d a b -> eant_term_transform M R r d u v -> Q d x y) ->
  (forall d a b u v x y, eas_h_typed M false a -> eas_h_typed M false u ->
    eas_binary_graph M eap_imp_pattern a u x -> eas_binary_graph M eap_imp_pattern b v y ->
    Q d a b -> Q d u v -> Q d x y) ->
  (forall d next a b x y, er_equality M d next -> eas_h_typed M false a ->
    eas_unary_graph M eap_not_pattern a x -> eas_unary_graph M eap_not_pattern b y ->
    Q next a b -> Q d x y) ->
  (forall d next a b x y, er_successor M d next -> eas_h_typed M false a ->
    eas_unary_graph M eap_all_pattern a x -> eas_unary_graph M eap_all_pattern b y ->
    Q next a b -> Q d x y) ->
  forall d x y, er_order M d C -> er_order M x C -> er_order M y C ->
    eant_selected3 M table C d x y -> eas_h_typed M false x -> Q d x y.
Proof.
  intros Hdef HC HE HMemb HI HN HA.
  assert (Hind : forall x, eanf_induction_property M C table Q x).
  { apply (ean_bounded_strong_induction M classic HM (eanf_induction_property M C table Q)
      (eanf_induction_definable M classic HM C table Q Hdef)).
    intros x IH Hx d y Hd Hy Hsel Htyped.
    destruct (eant_typed_formula_step M classic HM R r d table C x y Htyped HC Hd
      (HC d x y Hd Hx Hy Hsel)) as [H|[H|[H|[H|H]]]].
    - destruct H as (a & b & u & v & Ha & Hb & Hu & Hv & Hta & Htu & Hsource & Htarget & Hab & Huv).
      exact (HE d a b u v x y Hta Htu Hsource Htarget Hab Huv).
    - destruct H as (a & b & u & v & Ha & Hb & Hu & Hv & Hta & Htu & Hsource & Htarget & Hab & Huv).
      exact (HMemb d a b u v x y Hta Htu Hsource Htarget Hab Huv).
    - destruct H as (a & b & u & v & Ha & Hb & Hu & Hv & Hta & Htu & Hsource & Htarget & Hab & Huv).
      apply (HI d a b u v x y Hta Htu Hsource Htarget).
      + apply (IH a); [|exact Ha|exact Hd|exact Hb|exact Hab|exact Hta].
        eapply (eas_binary_child_strict M classic HM 0); [right; apply EAWCodeLeft, EAWCodeHere|exact Hsource].
      + apply (IH u); [|exact Hu|exact Hd|exact Hv|exact Huv|exact Htu].
        eapply (eas_binary_child_strict M classic HM 1); [right; apply EAWCodeRight, EAWCodeHere|exact Hsource].
    - destruct H as (a & b & Ha & Hb & Hta & Hsource & Htarget & next & Hnext & HnextC & Hab).
      apply (HN d next a b x y Hnext Hta Hsource Htarget).
      apply (IH a); [|exact Ha|exact HnextC|exact Hb|exact Hab|exact Hta].
      eapply (eas_unary_child_strict M classic HM); [right; apply EAWCodeHere|exact Hsource].
    - destruct H as (a & b & Ha & Hb & Hta & Hsource & Htarget & next & Hnext & HnextC & Hab).
      apply (HA d next a b x y Hnext Hta Hsource Htarget).
      apply (IH a); [|exact Ha|exact HnextC|exact Hb|exact Hab|exact Hta].
      eapply (eas_unary_child_strict M classic HM); [right; apply EAWCodeHere|exact Hsource]. }
  intros d x y Hd Hx Hy Hsel Htyped. exact (Hind x Hx d y Hd Hy Hsel Htyped).
Qed.

Theorem eant_formula_transform_eliminate R r
    (Q : er_carrier M -> er_carrier M -> er_carrier M -> Prop) :
  (exists q rhoQ, delta0b TEA q = true /\ forall d x y,
    er_formula_denote M (er_extend M y (er_extend M x (er_extend M d rhoQ))) q <-> Q d x y) ->
  (forall d a b u v x y, eas_h_typed M true a -> eas_h_typed M true u ->
    eas_binary_graph M eap_eq_pattern a u x -> eas_binary_graph M eap_eq_pattern b v y ->
    eant_term_transform M R r d a b -> eant_term_transform M R r d u v -> Q d x y) ->
  (forall d a b u v x y, eas_h_typed M true a -> eas_h_typed M true u ->
    eas_binary_graph M eap_mem_pattern a u x -> eas_binary_graph M eap_mem_pattern b v y ->
    eant_term_transform M R r d a b -> eant_term_transform M R r d u v -> Q d x y) ->
  (forall d a b u v x y, eas_h_typed M false a -> eas_h_typed M false u ->
    eas_binary_graph M eap_imp_pattern a u x -> eas_binary_graph M eap_imp_pattern b v y ->
    Q d a b -> Q d u v -> Q d x y) ->
  (forall d next a b x y, er_equality M d next -> eas_h_typed M false a ->
    eas_unary_graph M eap_not_pattern a x -> eas_unary_graph M eap_not_pattern b y ->
    Q next a b -> Q d x y) ->
  (forall d next a b x y, er_successor M d next -> eas_h_typed M false a ->
    eas_unary_graph M eap_all_pattern a x -> eas_unary_graph M eap_all_pattern b y ->
    Q next a b -> Q d x y) ->
  forall d x y, eant_formula_transform M R r d x y -> Q d x y.
Proof.
  intros Hdef HE HMemb HI HN HA d x y HG.
  destruct (eant_formula_transform_diagram M classic HM R r d x y HG)
    as [Htyped (dx & C & limit & Hdx & HC & Hlimit & table & Htable & Hroot & Hclosed)].
  apply (eant_formula_table_eliminate R r C table Q Hdef Hclosed HE HMemb HI HN HA d x y);
    [| |exact (ean_add_lower_right M classic HM dx y C HC)|exact Hroot|exact Htyped].
  - exact (ean_order_transitive M classic HM d dx C
      (ean_add_lower_left M classic HM d x dx Hdx) (ean_add_lower_left M classic HM dx y C HC)).
  - exact (ean_order_transitive M classic HM x dx C
      (ean_add_lower_right M classic HM d x dx Hdx) (ean_add_lower_left M classic HM dx y C HC)).
Qed.

Theorem eant_formula_transform_preserves_h R r :
  (forall d i out, eant_variable M R r d i out -> eas_h_typed M true out) ->
  forall d x y, eant_formula_transform M R r d x y -> eas_h_typed M false y.
Proof.
  intro HV. apply (eant_formula_transform_eliminate R r (fun _ _ y => eas_h_typed M false y)).
  - exists (eap_h_formula_graph (Var 0)), (enc_values M []). split; [exact eap_h_formula_template_delta0|].
    intros d x y. exact (eas_h_typed_denote M classic HM
      (er_extend M y (er_extend M x (er_extend M d (enc_values M [])))) false (Var 0) y ltac:(enc_eval A)).
  - intros d a b u v x y Ha Hu _ Htarget Hab Huv. apply (eas_h_eq_typed M classic HM b v y); [| |exact Htarget].
    + exact (eant_term_transform_preserves_h M classic HM R r d (HV d) a b Ha Hab).
    + exact (eant_term_transform_preserves_h M classic HM R r d (HV d) u v Hu Huv).
  - intros d a b u v x y Ha Hu _ Htarget Hab Huv. apply (eas_h_mem_typed M classic HM b v y); [| |exact Htarget].
    + exact (eant_term_transform_preserves_h M classic HM R r d (HV d) a b Ha Hab).
    + exact (eant_term_transform_preserves_h M classic HM R r d (HV d) u v Hu Huv).
  - intros d a b u v x y _ _ _ Htarget Hb Hv. exact (eas_h_imp_typed M classic HM b v y Hb Hv Htarget).
  - intros d next a b x y _ _ _ Htarget Hb. exact (eas_h_not_typed M classic HM b y Hb Htarget).
  - intros d next a b x y _ _ _ Htarget Hb. exact (eas_h_all_typed M classic HM b y Hb Htarget).
Qed.

Theorem eant_rename_formula_preserves_h r d x y :
  eant_formula_transform M eapt_rename_variable r d x y -> eas_h_typed M false y.
Proof.
  apply (eant_formula_transform_preserves_h eapt_rename_variable r).
  intros depth i out H. apply (eant_rename_variable_denote M classic HM) in H
    as [[_ Hvar]|[_ [j [_ Hvar]]]]; eapply eas_h_var_typed; eassumption.
Qed.

End FormulaElimination.
Print Assumptions eant_formula_transform_eliminate.
Print Assumptions eant_formula_transform_preserves_h.
Print Assumptions eant_rename_formula_preserves_h.
