(** Truth-table agreement for exact native formula transformations.  The
    assignment relation is explicitly Delta0 and is stable under the same
    quantified value on both sides. All assignment updates are relations. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeFieldSemantics EANativeTowerSemantics EAProofSyntaxPatterns EAProofSyntaxHConstructors
  EAProofNativePatterns EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping EAProofNativeContextTruth
  EAProofNativeTransformValues EAProofNativeTransformGraph EAProofNativeTransformFormulaGraph
  EAProofNativeTransformElimination EAProofNativeTransformFormulaElimination EAProofNativeTransformTruthInduction
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionTerms EACodedSatisfactionTables
  EACodedSatisfactionTruthLaws EACodedSatisfactionTruncationSemantics EACodedSatisfactionTruncation
  EACodedSatisfactionTruncationLaws EACodedSatisfactionQuantifierLaws.
Import ListNotations.
Unset Implicit Arguments.

Section TruthTransport.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Variables cap D slots stride values truths c w n B vlength tlength k : er_carrier M.
Hypothesis Hvalues : ecs_term_table M cap D slots stride c w n B vlength values.
Hypothesis Htruths : ecs_truth_table M cap D stride values tlength truths.
Hypothesis Hsuccessor : er_successor M k slots.
Hypothesis Hcapacity : ecs_capacity M D k stride.
Variable E : er_carrier M -> er_carrier M -> er_carrier M -> Prop.
Variable R : formula.
Variable replacement : er_carrier M.
Hypothesis HEdef : exists q rhoE, delta0b TEA q = true /\ forall d left right,
  er_formula_denote M (er_extend M right (er_extend M left (er_extend M d rhoE))) q <-> E d left right.
Hypothesis HEdepth : forall d next left right, er_equality M d next -> E d left right -> E next left right.
Hypothesis HEpush : forall d next left right value left' right', er_successor M d next ->
  E d left right -> ~er_order M D value ->
  ecs_truncated_push M left D stride value left' -> ecs_truncated_push M right D stride value right' ->
  E next left' right'.
Hypothesis Hvariable : forall d i out, eant_variable M R replacement d i out -> eas_h_typed M true out.
Hypothesis Hterms : forall d x y left right, eas_h_typed M true x ->
  eant_term_transform M R replacement d x y -> er_order M x cap -> er_order M y cap ->
  ecs_assignment M left D slots -> ecs_assignment M right D slots ->
  ~er_order M stride left -> ~er_order M stride right -> E d left right ->
  forall v, ecs_value M values D stride x left v <-> ecs_value M values D stride y right v.

Lemma eant_atomic_transform_truth (membership : bool) d a b u v x y :
  eas_h_typed M true a -> eas_h_typed M true u ->
  eas_binary_graph M (if membership then eap_mem_pattern else eap_eq_pattern) a u x ->
  eas_binary_graph M (if membership then eap_mem_pattern else eap_eq_pattern) b v y ->
  eant_term_transform M R replacement d a b -> eant_term_transform M R replacement d u v ->
  eanf_truth_agreement M cap D slots stride truths E d x y.
Proof.
  intros Ha Hu Hsource Htarget Hab Huv.
  pose proof (eant_term_transform_preserves_h M classic HM R replacement d (Hvariable d) a b Ha Hab) as Hb.
  pose proof (eant_term_transform_preserves_h M classic HM R replacement d (Hvariable d) u v Hu Huv) as Hv.
  split.
  - destruct membership; [exact (eas_h_mem_typed M classic HM b v y Hb Hv Htarget)
      |exact (eas_h_eq_typed M classic HM b v y Hb Hv Htarget)].
  - intros Hxc Hyc left right Hls Hrs Hl Hr Hleft Hright HE.
    destruct (ecs_atomic_children M classic HM membership a u x Hsource) as [Hxa Hxu],
      (ecs_atomic_children M classic HM membership b v y Htarget) as [Hyb Hyv].
    pose proof (ecs_child_cap M classic HM a x cap Hxa Hxc) as Hac.
    pose proof (ecs_child_cap M classic HM u x cap Hxu Hxc) as Huc.
    pose proof (ecs_child_cap M classic HM b y cap Hyb Hyc) as Hbc.
    pose proof (ecs_child_cap M classic HM v y cap Hyv Hyc) as Hvc.
    destruct (ecs_term_table_values M classic HM cap D slots stride c w n B vlength values a left Hvalues Hac Hl)
      as [va [Hva [Hav _]]],
      (ecs_term_table_values M classic HM cap D slots stride c w n B vlength values u left Hvalues Huc Hl)
      as [vu [Hvu [Huvv _]]].
    rewrite (ecs_truth_table_atomic M classic HM membership cap D stride values truths tlength a u x left va vu
      Htruths Hxc Hl Ha Hu Hsource Hva Hvu Hav Huvv),
      (ecs_truth_table_atomic M classic HM membership cap D stride values truths tlength b v y right va vu
        Htruths Hyc Hr Hb Hv Htarget Hva Hvu
        (proj1 (Hterms d a b left right Ha Hab Hac Hbc Hleft Hright Hl Hr HE va) Hav)
        (proj1 (Hterms d u v left right Hu Huv Huc Hvc Hleft Hright Hl Hr HE vu) Huvv)).
    reflexivity.
Qed.

Theorem eant_formula_truth_transport d x y :
  eant_formula_transform M R replacement d x y -> eanf_truth_agreement M cap D slots stride truths E d x y.
Proof.
  apply (eant_formula_transform_eliminate M classic HM R replacement
    (eanf_truth_agreement M cap D slots stride truths E)).
  - exact (eanf_truth_witness M classic HM E cap D slots stride truths HEdef).
  - apply (eant_atomic_transform_truth false).
  - apply (eant_atomic_transform_truth true).
  - intros depth a b u v source target Ha Hu Hsource Htarget [Hb IHab] [Hv IHuv].
    split; [exact (eas_h_imp_typed M classic HM b v target Hb Hv Htarget)|].
    intros Hsc Htc left right Hls Hrs Hl Hr Hleft Hright HE.
    destruct (eac_imp_child_bounds M classic HM cap a u source Hsc Hsource) as [Hac Huc],
      (eac_imp_child_bounds M classic HM cap b v target Htc Htarget) as [Hbc Hvc].
    rewrite (ecs_truth_table_imp M classic HM cap D stride values truths tlength a u source left
      Htruths Hsc Hl Ha Hu Hsource),
      (ecs_truth_table_imp M classic HM cap D stride values truths tlength b v target right
      Htruths Htc Hr Hb Hv Htarget),
      (IHab Hac Hbc left right Hls Hrs Hl Hr Hleft Hright HE),
      (IHuv Huc Hvc left right Hls Hrs Hl Hr Hleft Hright HE). reflexivity.
  - intros depth next a b source target Hnext Ha Hsource Htarget [Hb IH].
    split; [exact (eas_h_not_typed M classic HM b target Hb Htarget)|].
    intros Hsc Htc left right Hls Hrs Hl Hr Hleft Hright HE.
    assert (Hac : er_order M a cap).
    { eapply (ecs_child_cap M classic HM a source cap); [|exact Hsc].
      eapply (eas_unary_child_strict M classic HM); [right; apply EAWCodeHere|exact Hsource]. }
    assert (Hbc : er_order M b cap).
    { eapply (ecs_child_cap M classic HM b target cap); [|exact Htc].
      eapply (eas_unary_child_strict M classic HM); [right; apply EAWCodeHere|exact Htarget]. }
    rewrite (ecs_truth_table_not M classic HM cap D stride values truths tlength a source left Htruths Hsc Hl Ha Hsource),
      (ecs_truth_table_not M classic HM cap D stride values truths tlength b target right Htruths Htc Hr Hb Htarget),
      (IH Hac Hbc left right Hls Hrs Hl Hr Hleft Hright (HEdepth depth next left right Hnext HE)). reflexivity.
  - intros depth next a b source target Hnext Ha Hsource Htarget [Hb IH].
    split; [exact (eas_h_all_typed M classic HM b target Hb Htarget)|].
    intros Hsc Htc left right Hls Hrs Hl Hr Hleft Hright HE.
    assert (Hac : er_order M a cap).
    { eapply (ecs_child_cap M classic HM a source cap); [|exact Hsc].
      eapply (eas_unary_child_strict M classic HM); [right; apply EAWCodeHere|exact Hsource]. }
    assert (Hbc : er_order M b cap).
    { eapply (ecs_child_cap M classic HM b target cap); [|exact Htc].
      eapply (eas_unary_child_strict M classic HM); [right; apply EAWCodeHere|exact Htarget]. }
    rewrite (ecs_truth_table_all M classic HM cap D stride values truths tlength k a source left
      Htruths Hsc Hl Hcapacity Ha Hsource),
      (ecs_truth_table_all M classic HM cap D stride values truths tlength k b target right
      Htruths Htc Hr Hcapacity Hb Htarget).
    split; intros Hall value Hvalue updated Hpush.
    + destruct (ecs_quantifier_assignment_total M classic HM left D stride value k slots
        Hsuccessor Hcapacity Hleft Hvalue) as [left' [Hl' [Hleft' Hpush']]].
      pose proof (ecs_truncated_push_bound M classic HM right D stride value updated k Hcapacity Hvalue Hpush) as Hr'.
      pose proof (ecs_truncated_push_assignment M classic HM right D stride value updated k slots
        Hsuccessor Hcapacity Hright Hvalue Hpush) as Hright'.
      apply (proj1 (IH Hac Hbc left' updated
        (ecs_strict_weak M classic HM left' stride Hl') (ecs_strict_weak M classic HM updated stride Hr')
        Hl' Hr' Hleft' Hright' (HEpush depth next left right value left' updated Hnext HE Hvalue Hpush' Hpush))).
      exact (Hall value Hvalue left' Hpush').
    + destruct (ecs_quantifier_assignment_total M classic HM right D stride value k slots
        Hsuccessor Hcapacity Hright Hvalue) as [right' [Hr' [Hright' Hpush']]].
      pose proof (ecs_truncated_push_bound M classic HM left D stride value updated k Hcapacity Hvalue Hpush) as Hl'.
      pose proof (ecs_truncated_push_assignment M classic HM left D stride value updated k slots
        Hsuccessor Hcapacity Hleft Hvalue Hpush) as Hleft'.
      apply (proj2 (IH Hac Hbc updated right'
        (ecs_strict_weak M classic HM updated stride Hl') (ecs_strict_weak M classic HM right' stride Hr')
        Hl' Hr' Hleft' Hright' (HEpush depth next left right value updated right' Hnext HE Hvalue Hpush Hpush'))).
      exact (Hall value Hvalue right' Hpush').
Qed.

End TruthTransport.
Print Assumptions eant_formula_truth_transport.
