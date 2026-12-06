(** Native formula-transform elimination when both endpoint formulas are
    H-typed. Raw replacement terms remain unrestricted. The target grammar
    is used only to parse the literal accepted output and its children. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeCodingAlgebra EANativeCodingSyntax EANativeEvalTactics
  EABoundedStrongInduction EAProofSyntaxH EAProofSyntaxHConstructors
  EAProofNativePatterns EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping EAProofNativePrefixInduction
  EAProofNativeTransformValues EAProofNativeTransformGraph EAProofNativeTransformFormula
  EAProofNativeTransformFormulaGraph EAProofNativeTransformFormulaViews EAProofNativeTransformTargetTyping
  EAProofNativeFormulaTransformInduction.
Import ListNotations.
Unset Implicit Arguments.

Section BothElimination.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Variable R : formula.
Variable replacement : er_carrier M.
Hypothesis Hterms : forall W depth x source out, eas_h_typed M true x ->
  eant_term_transform M R replacement depth source out -> epr_compare M W x out.

Lemma eant_formula_target_guard_witness (Q : er_carrier M -> er_carrier M -> er_carrier M -> Prop) :
  (exists q rhoQ, delta0b TEA q = true /\ forall d x y,
    er_formula_denote M (er_extend M y (er_extend M x (er_extend M d rhoQ))) q <-> Q d x y) ->
  exists q rhoQ, delta0b TEA q = true /\ forall d x y,
    er_formula_denote M (er_extend M y (er_extend M x (er_extend M d rhoQ))) q <->
      (eas_h_typed M false y -> Q d x y).
Proof.
  intros [q [rhoQ [Hq HQ]]]. exists (Imp (eap_h_formula_graph (Var 0)) q),rhoQ.
  split.
  - apply delta0b_correct in Hq as [Wq Bq]. apply delta0b_correct. split.
    + change (formula_wf TEA q = true). exact Wq.
    + apply B_Imp; [apply eap_h_diagram_bounded|exact Bq].
  - intros d x y. change ((er_formula_denote M (er_extend M y (er_extend M x (er_extend M d rhoQ)))
      (eap_h_formula_graph (Var 0)) ->
      er_formula_denote M (er_extend M y (er_extend M x (er_extend M d rhoQ))) q) <->
      (eas_h_typed M false y -> Q d x y)).
    rewrite HQ, (eas_h_typed_denote M classic HM
      (er_extend M y (er_extend M x (er_extend M d rhoQ))) false (Var 0) y ltac:(enc_eval A)). reflexivity.
Qed.

Theorem eant_formula_both_table_eliminate C table
    (Q : er_carrier M -> er_carrier M -> er_carrier M -> Prop) :
  (exists q rhoQ, delta0b TEA q = true /\ forall d x y,
    er_formula_denote M (er_extend M y (er_extend M x (er_extend M d rhoQ))) q <-> Q d x y) ->
  eant_formula_closed M R replacement table C ->
  (forall d a b u v x y, eas_h_typed M true a -> eas_h_typed M true b ->
    eas_h_typed M true u -> eas_h_typed M true v ->
    eas_binary_graph M eap_eq_pattern a u x -> eas_binary_graph M eap_eq_pattern b v y ->
    eant_term_transform M R replacement d a b -> eant_term_transform M R replacement d u v -> Q d x y) ->
  (forall d a b u v x y, eas_h_typed M true a -> eas_h_typed M true b ->
    eas_h_typed M true u -> eas_h_typed M true v ->
    eas_binary_graph M eap_mem_pattern a u x -> eas_binary_graph M eap_mem_pattern b v y ->
    eant_term_transform M R replacement d a b -> eant_term_transform M R replacement d u v -> Q d x y) ->
  (forall d a b u v x y, eas_h_typed M false a -> eas_h_typed M false b ->
    eas_h_typed M false u -> eas_h_typed M false v ->
    eas_binary_graph M eap_imp_pattern a u x -> eas_binary_graph M eap_imp_pattern b v y ->
    Q d a b -> Q d u v -> Q d x y) ->
  (forall d next a b x y, er_equality M d next -> eas_h_typed M false a -> eas_h_typed M false b ->
    eas_unary_graph M eap_not_pattern a x -> eas_unary_graph M eap_not_pattern b y ->
    Q next a b -> Q d x y) ->
  (forall d next a b x y, er_successor M d next -> eas_h_typed M false a -> eas_h_typed M false b ->
    eas_unary_graph M eap_all_pattern a x -> eas_unary_graph M eap_all_pattern b y ->
    Q next a b -> Q d x y) ->
  forall d x y, er_order M d C -> er_order M x C -> er_order M y C ->
    eant_selected3 M table C d x y -> eas_h_typed M false x -> eas_h_typed M false y -> Q d x y.
Proof.
  intros Hdef HC HE HMemb HI HN HA.
  pose (P := fun d x y => eas_h_typed M false y -> Q d x y).
  assert (Hind : forall x, eanf_induction_property M C table P x).
  { apply (ean_bounded_strong_induction M classic HM (eanf_induction_property M C table P)
      (eanf_induction_definable M classic HM C table P (eant_formula_target_guard_witness Q Hdef))).
    intros x IH Hx d y Hd Hy Hsel Htyped HtargetTyped.
    destruct (eant_typed_formula_step M classic HM R replacement d table C x y Htyped HC Hd
      (HC d x y Hd Hx Hy Hsel)) as [H|[H|[H|[H|H]]]].
    - destruct H as (a & b & u & v & Ha & Hb & Hu & Hv & Hta & Htu & Hsource & Htarget & Hab & Huv).
      destruct (eant_atomic_targets_typed M classic HM R replacement Hterms false d a b v y
        HtargetTyped Htarget Hab) as [Htb Htv].
      exact (HE d a b u v x y Hta Htb Htu Htv Hsource Htarget Hab Huv).
    - destruct H as (a & b & u & v & Ha & Hb & Hu & Hv & Hta & Htu & Hsource & Htarget & Hab & Huv).
      destruct (eant_atomic_targets_typed M classic HM R replacement Hterms true d a b v y
        HtargetTyped Htarget Hab) as [Htb Htv].
      exact (HMemb d a b u v x y Hta Htb Htu Htv Hsource Htarget Hab Huv).
    - destruct H as (a & b & u & v & Ha & Hb & Hu & Hv & Hta & Htu & Hsource & Htarget & Hab & Huv).
      destruct (eant_imp_targets_typed M classic HM R replacement Hterms C table d a b v y
        HtargetTyped HC Hd Ha Hb Hab Htarget) as [Htb Htv].
      apply (HI d a b u v x y Hta Htb Htu Htv Hsource Htarget).
      + apply (IH a); [|exact Ha|exact Hd|exact Hb|exact Hab|exact Hta|exact Htb].
        eapply (eas_binary_child_strict M classic HM 0); [right; apply EAWCodeLeft, EAWCodeHere|exact Hsource].
      + apply (IH u); [|exact Hu|exact Hd|exact Hv|exact Huv|exact Htu|exact Htv].
        eapply (eas_binary_child_strict M classic HM 1); [right; apply EAWCodeRight, EAWCodeHere|exact Hsource].
    - destruct H as (a & b & Ha & Hb & Hta & Hsource & Htarget & next & Hnext & HnextC & Hab).
      pose proof (eant_not_target_typed M classic HM b y HtargetTyped Htarget) as Htb.
      apply (HN d next a b x y Hnext Hta Htb Hsource Htarget).
      apply (IH a); [|exact Ha|exact HnextC|exact Hb|exact Hab|exact Hta|exact Htb].
      eapply (eas_unary_child_strict M classic HM); [right; apply EAWCodeHere|exact Hsource].
    - destruct H as (a & b & Ha & Hb & Hta & Hsource & Htarget & next & Hnext & HnextC & Hab).
      pose proof (eant_all_target_typed M classic HM b y HtargetTyped Htarget) as Htb.
      apply (HA d next a b x y Hnext Hta Htb Hsource Htarget).
      apply (IH a); [|exact Ha|exact HnextC|exact Hb|exact Hab|exact Hta|exact Htb].
      eapply (eas_unary_child_strict M classic HM); [right; apply EAWCodeHere|exact Hsource]. }
  intros d x y Hd Hx Hy Hsel Htyped. exact (Hind x Hx d y Hd Hy Hsel Htyped).
Qed.

Theorem eant_formula_both_transform_eliminate
    (Q : er_carrier M -> er_carrier M -> er_carrier M -> Prop) :
  (exists q rhoQ, delta0b TEA q = true /\ forall d x y,
    er_formula_denote M (er_extend M y (er_extend M x (er_extend M d rhoQ))) q <-> Q d x y) ->
  (forall d a b u v x y, eas_h_typed M true a -> eas_h_typed M true b ->
    eas_h_typed M true u -> eas_h_typed M true v ->
    eas_binary_graph M eap_eq_pattern a u x -> eas_binary_graph M eap_eq_pattern b v y ->
    eant_term_transform M R replacement d a b -> eant_term_transform M R replacement d u v -> Q d x y) ->
  (forall d a b u v x y, eas_h_typed M true a -> eas_h_typed M true b ->
    eas_h_typed M true u -> eas_h_typed M true v ->
    eas_binary_graph M eap_mem_pattern a u x -> eas_binary_graph M eap_mem_pattern b v y ->
    eant_term_transform M R replacement d a b -> eant_term_transform M R replacement d u v -> Q d x y) ->
  (forall d a b u v x y, eas_h_typed M false a -> eas_h_typed M false b ->
    eas_h_typed M false u -> eas_h_typed M false v ->
    eas_binary_graph M eap_imp_pattern a u x -> eas_binary_graph M eap_imp_pattern b v y ->
    Q d a b -> Q d u v -> Q d x y) ->
  (forall d next a b x y, er_equality M d next -> eas_h_typed M false a -> eas_h_typed M false b ->
    eas_unary_graph M eap_not_pattern a x -> eas_unary_graph M eap_not_pattern b y ->
    Q next a b -> Q d x y) ->
  (forall d next a b x y, er_successor M d next -> eas_h_typed M false a -> eas_h_typed M false b ->
    eas_unary_graph M eap_all_pattern a x -> eas_unary_graph M eap_all_pattern b y ->
    Q next a b -> Q d x y) ->
  forall d x y, eant_formula_transform M R replacement d x y -> eas_h_typed M false y -> Q d x y.
Proof.
  intros Hdef HE HMemb HI HN HA d x y HG HtargetTyped.
  destruct (eant_formula_transform_diagram M classic HM R replacement d x y HG)
    as [Htyped (dx & C & limit & Hdx & HC & Hlimit & table & Htable & Hroot & Hclosed)].
  apply (eant_formula_both_table_eliminate C table Q Hdef Hclosed HE HMemb HI HN HA d x y);
    [| |exact (ean_add_lower_right M classic HM dx y C HC)|exact Hroot|exact Htyped|exact HtargetTyped].
  - exact (ean_order_transitive M classic HM d dx C
      (ean_add_lower_left M classic HM d x dx Hdx) (ean_add_lower_left M classic HM dx y C HC)).
  - exact (ean_order_transitive M classic HM x dx C
      (ean_add_lower_right M classic HM d x dx Hdx) (ean_add_lower_left M classic HM dx y C HC)).
Qed.

End BothElimination.
Print Assumptions eant_formula_both_transform_eliminate.
