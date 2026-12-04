(** Elimination of native raw-term transformation tables on H sources.
    Every use of induction supplies an actual original-EA Delta0 formula
    for the desired two-code property. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeCodingAlgebra EANativeCodingSyntax EANativeEvalTactics
  EABoundedStrongInduction EAProofSyntaxH EAProofSyntaxHConstructors
  EAProofSyntaxTransformTermInstances EAProofSyntaxTransformSubstitution
  EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping EAProofNativeTransformValues
  EAProofNativeTransformTerm EAProofNativeTransformGraph EAProofNativeTransformVariable
  EAProofNativeTransformTermViews EAProofNativeTransformInduction.
Import ListNotations.
Unset Implicit Arguments.

Section NativeElimination.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eant_term_table_eliminate R r d C table (Q : er_carrier M -> er_carrier M -> Prop) :
  (exists q rhoQ, delta0b TEA q = true /\ forall x y,
    er_formula_denote M (er_extend M y (er_extend M x rhoQ)) q <-> Q x y) ->
  eant_term_closed M R r d table C ->
  (forall n x y, eas_var_graph M n x -> eant_variable M R r d n y -> Q x y) ->
  (forall a b x y, eas_h_typed M true a -> eas_unary_graph M eap_vh_pattern a x ->
    eas_unary_graph M eap_vh_pattern b y -> Q a b -> Q x y) ->
  forall x y, er_order M x C -> er_order M y C -> eant_selected2 M table C x y ->
    eas_h_typed M true x -> Q x y.
Proof.
  intros Hdef HC HV HH.
  assert (HI : forall x, eant_induction_property M C table Q x).
  { apply (ean_bounded_strong_induction M classic HM (eant_induction_property M C table Q)
      (eant_induction_definable M classic HM C table Q Hdef)).
    intros x IH Hx y Hy Hsel Htyped.
    destruct (eant_typed_term_step M classic HM R r d table C x y Htyped (HC x y Hx Hy Hsel))
      as [[n [Hvar HR]]|(a & b & Ha & Hb & Hxa & Hta & Hsource & Htarget & Hchild)].
    - exact (HV n x y Hvar HR).
    - exact (HH a b x y Hta Hsource Htarget (IH a Hxa Ha b Hb Hchild Hta)). }
  intros x y Hx Hy Hsel Htyped. exact (HI x Hx y Hy Hsel Htyped).
Qed.

Theorem eant_term_transform_eliminate R r d (Q : er_carrier M -> er_carrier M -> Prop) :
  (exists q rhoQ, delta0b TEA q = true /\ forall x y,
    er_formula_denote M (er_extend M y (er_extend M x rhoQ)) q <-> Q x y) ->
  (forall n x y, eas_var_graph M n x -> eant_variable M R r d n y -> Q x y) ->
  (forall a b x y, eas_h_typed M true a -> eas_unary_graph M eap_vh_pattern a x ->
    eas_unary_graph M eap_vh_pattern b y -> Q a b -> Q x y) ->
  forall x y, eas_h_typed M true x -> eant_term_transform M R r d x y -> Q x y.
Proof.
  intros Hdef HV HH x y Htyped Hgraph.
  destruct (eant_term_transform_diagram M classic HM R r d x y Hgraph) as (C & limit & Hsum & Hlimit & table & Htable & Hroot & HC).
  exact (eant_term_table_eliminate R r d C table Q Hdef HC HV HH x y
    (ean_add_lower_left M classic HM x y C Hsum) (ean_add_lower_right M classic HM x y C Hsum) Hroot Htyped).
Qed.

Theorem eant_term_transform_preserves_h R r d :
  (forall n out, eant_variable M R r d n out -> eas_h_typed M true out) ->
  forall x y, eas_h_typed M true x -> eant_term_transform M R r d x y -> eas_h_typed M true y.
Proof.
  intro HV. apply (eant_term_transform_eliminate R r d (fun _ y => eas_h_typed M true y)).
  - exists (eap_h_term_graph (Var 0)), (enc_values M []). split; [exact eap_h_term_template_delta0|].
    intros x y. exact (eas_h_typed_denote M classic HM (er_extend M y (er_extend M x (enc_values M []))) true (Var 0) y ltac:(enc_eval A)).
  - intros n x y _ HR. exact (HV n y HR).
  - intros a b x y Ha Hx Hy Hb. exact (eas_h_vh_typed M classic HM b y Hb Hy).
Qed.

Theorem eant_lift_transform_preserves_h r d x y : eas_h_typed M true x ->
  eant_term_transform M eapt_lift_variable r d x y -> eas_h_typed M true y.
Proof.
  apply (eant_term_transform_preserves_h eapt_lift_variable r d). intros n out H.
  apply (eant_lift_variable_denote M classic HM) in H as [nd [Hnd Hvar]].
  exact (eas_h_var_typed M classic HM nd out Hvar).
Qed.
Theorem eant_lift_preserves_h d x y : eas_h_typed M true x -> eant_lift_graph M d x y -> eas_h_typed M true y.
Proof. intros Hx [z [_ H]]. exact (eant_lift_transform_preserves_h z d x y Hx H). Qed.

Theorem eant_rename_transform_preserves_h r d x y : eas_h_typed M true x ->
  eant_term_transform M eapt_rename_variable r d x y -> eas_h_typed M true y.
Proof.
  apply (eant_term_transform_preserves_h eapt_rename_variable r d). intros n out H.
  apply (eant_rename_variable_denote M classic HM) in H as [[_ Hvar]|[_ [sn [_ Hvar]]]];
    eapply eas_h_var_typed; eassumption.
Qed.

Theorem eant_subst_transform_preserves_h r d x y : eas_h_typed M true r -> eas_h_typed M true x ->
  eant_term_transform M eapt_subst_variable r d x y -> eas_h_typed M true y.
Proof.
  intro Hr. apply (eant_term_transform_preserves_h eapt_subst_variable r d). intros n out H.
  apply (eant_subst_variable_denote M classic HM) in H as [[_ Hvar]|[[_ Hlift]|[j [_ [_ [_ Hvar]]]]]].
  - exact (eas_h_var_typed M classic HM n out Hvar).
  - exact (eant_lift_preserves_h d r out Hr Hlift).
  - exact (eas_h_var_typed M classic HM j out Hvar).
Qed.

End NativeElimination.
Print Assumptions eant_term_transform_eliminate.
Print Assumptions eant_lift_transform_preserves_h.
Print Assumptions eant_rename_transform_preserves_h.
Print Assumptions eant_subst_transform_preserves_h.
