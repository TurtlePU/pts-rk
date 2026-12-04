(** Backward elimination of exact raw-term transformation tables.  Target
    H typing excludes retained foreign constructors; unused replacement
    terms remain unrestricted by the original accepted graph. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeCodingAlgebra EANativeCodingSyntax EANativeEvalTactics
  EABoundedStrongInduction EAProofSyntaxH EAProofSyntaxHConstructors
  EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping EAProofNativeTransformValues
  EAProofNativeTransformTerm EAProofNativeTransformGraph EAProofNativeTransformVariable
  EAProofNativeTransformInverseViews EAProofNativeTransformInverseInduction.
Import ListNotations.
Unset Implicit Arguments.

Section NativeInverseElimination.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eant_term_table_inverse_eliminate R r d C table
    (Q : er_carrier M -> er_carrier M -> Prop) :
  (exists q rhoQ, delta0b TEA q = true /\ forall x y,
    er_formula_denote M (er_extend M y (er_extend M x rhoQ)) q <-> Q x y) ->
  eant_term_closed M R r d table C ->
  (forall n x y, eas_var_graph M n x -> eant_variable M R r d n y ->
    eas_h_typed M true y -> Q x y) ->
  (forall a b x y, eas_h_typed M true b -> eas_unary_graph M eap_vh_pattern a x ->
    eas_unary_graph M eap_vh_pattern b y -> Q a b -> Q x y) ->
  forall x y, er_order M x C -> er_order M y C -> eant_selected2 M table C x y ->
    eas_h_typed M true y -> Q x y.
Proof.
  intros Hdef HC HV HH.
  assert (HI : forall y, eant_inverse_induction_property M C table Q y).
  { apply (ean_bounded_strong_induction M classic HM (eant_inverse_induction_property M C table Q)
      (eant_inverse_induction_definable M classic HM C table Q Hdef)).
    intros y IH Hy x Hx Hsel Htyped.
    destruct (eant_typed_inverse_step M classic HM R r d table C x y Htyped (HC x y Hx Hy Hsel))
      as [[n [Hvar HR]]|(a & b & Ha & Hb & Hyb & Htb & Hsource & Htarget & Hchild)].
    - exact (HV n x y Hvar HR Htyped).
    - exact (HH a b x y Htb Hsource Htarget (IH b Hyb Hb a Ha Hchild Htb)). }
  intros x y Hx Hy Hsel Htyped. exact (HI y Hy x Hx Hsel Htyped).
Qed.

Theorem eant_term_transform_inverse_eliminate R r d
    (Q : er_carrier M -> er_carrier M -> Prop) :
  (exists q rhoQ, delta0b TEA q = true /\ forall x y,
    er_formula_denote M (er_extend M y (er_extend M x rhoQ)) q <-> Q x y) ->
  (forall n x y, eas_var_graph M n x -> eant_variable M R r d n y ->
    eas_h_typed M true y -> Q x y) ->
  (forall a b x y, eas_h_typed M true b -> eas_unary_graph M eap_vh_pattern a x ->
    eas_unary_graph M eap_vh_pattern b y -> Q a b -> Q x y) ->
  forall x y, eas_h_typed M true y -> eant_term_transform M R r d x y -> Q x y.
Proof.
  intros Hdef HV HH x y Htyped Hgraph.
  destruct (eant_term_transform_diagram M classic HM R r d x y Hgraph)
    as (C & limit & Hsum & Hlimit & table & Htable & Hroot & HC).
  exact (eant_term_table_inverse_eliminate R r d C table Q Hdef HC HV HH x y
    (ean_add_lower_left M classic HM x y C Hsum)
    (ean_add_lower_right M classic HM x y C Hsum) Hroot Htyped).
Qed.

Theorem eant_term_transform_reflects_h R r d x y :
  eas_h_typed M true y -> eant_term_transform M R r d x y -> eas_h_typed M true x.
Proof.
  apply (eant_term_transform_inverse_eliminate R r d (fun x _ => eas_h_typed M true x)).
  - exists (eap_h_term_graph (Var 1)), (enc_values M []). split.
    + apply delta0b_correct. split; [reflexivity|apply eap_h_diagram_bounded].
    + intros a b. exact (eas_h_typed_denote M classic HM
        (er_extend M b (er_extend M a (enc_values M []))) true (Var 1) a ltac:(enc_eval A)).
  - intros i a b Hvar _ _. exact (eas_h_var_typed M classic HM i a Hvar).
  - intros a b u v _ Hu _ Ha. exact (eas_h_vh_typed M classic HM a u Ha Hu).
Qed.

Theorem eant_lift_reflects_h d x y : eas_h_typed M true y ->
  eant_lift_graph M d x y -> eas_h_typed M true x.
Proof. intros Hy [z [_ H]]. exact (eant_term_transform_reflects_h _ z d x y Hy H). Qed.

End NativeInverseElimination.
Print Assumptions eant_term_transform_inverse_eliminate.
Print Assumptions eant_term_transform_reflects_h.
Print Assumptions eant_lift_reflects_h.
