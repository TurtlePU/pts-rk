(** Literal native cutoff-renaming preserves coded truth, including the
    zero-cutoff quantifier axiom and the cutoff-one separation shift. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeCodingSyntax EANativeFieldSemantics EANativeTowerSemantics
  EAProofSyntaxTransformTermInstances EAProofNativeSyntaxTyping EAProofNativeAtomsVariable
  EAProofNativeTransformValues EAProofNativeTransformGraph EAProofNativeTransformVariable
  EAProofNativeTransformFormulaGraph EAProofNativeTransformElimination EAProofNativeTransformValueTransport
  EAProofNativeTransformAssignmentsSyntax EAProofNativeTransformAssignments
  EAProofNativeTransformTruthInduction EAProofNativeTransformTruthTransport
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionTerms
  EACodedSatisfactionTermLaws EACodedSatisfactionTables EACodedSatisfactionTruncationSemantics
  EACodedSatisfactionTruncation EACodedSatisfactionTruncationLaws.
Import ListNotations.
Unset Implicit Arguments.

Section Renaming.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Variables cap D slots stride values truths c w n B z vlength tlength k : er_carrier M.
Hypothesis Hz : er_zero M z.
Hypothesis Hhead : ean_field M c w z D.
Hypothesis Htrace : ent_tower_trace M c w n B.
Hypothesis Hvalues : ecs_term_table M cap D slots stride c w n B vlength values.
Hypothesis Htruths : ecs_truth_table M cap D stride values tlength truths.
Hypothesis Hslots : ~er_order M slots cap.
Hypothesis Hsuccessor : er_successor M k slots.
Hypothesis Hcapacity : ecs_capacity M D k stride.

Theorem eant_rename_values r d x y left right : eas_h_typed M true x ->
  eant_term_transform M eapt_rename_variable r d x y -> er_order M x cap -> er_order M y cap ->
  ecs_assignment M left D slots -> ecs_assignment M right D slots ->
  ~er_order M stride left -> ~er_order M stride right -> eant_rename_assignments M cap D d left right ->
  forall v, ecs_value M values D stride x left v <-> ecs_value M values D stride y right v.
Proof.
  intros Hx HG Hxc Hyc Hleft Hright Hl Hr [Hlow Hhigh].
  apply (eant_term_value_transport M classic HM cap D slots stride values c w n B z vlength
    Hz Hhead Htrace Hvalues Hslots eapt_rename_variable r d left right x y Hleft Hright Hl Hr);
    [|exact Hx|exact (eant_rename_transform_preserves_h M classic HM r d x y Hx HG)|exact HG|exact Hxc|exact Hyc].
  intros i out Hi Hout HR _ v Hv.
  apply (eant_rename_variable_denote M classic HM) in HR as [[Hbelow Hvar]|[Habove [j [Hij Hvar]]]].
  - rewrite (ecs_term_table_var M classic HM cap D slots stride values c w n B z vlength out right i v
      Hz Hhead Htrace Hvalues Hslots Hout Hright Hr Hvar). exact (Hlow i v Hi Hv Hbelow).
  - rewrite (ecs_term_table_var M classic HM cap D slots stride values c w n B z vlength out right j v
      Hz Hhead Htrace Hvalues Hslots Hout Hright Hr Hvar).
    exact (Hhigh i j v Hi
      (ean_order_transitive M classic HM j out cap (eana_var_payload_bound M classic HM j out Hvar) Hout)
      Hv Habove Hij).
Qed.

Theorem eant_rename_truth r d x y : eant_formula_transform M eapt_rename_variable r d x y ->
  eanf_truth_agreement M cap D slots stride truths (eant_rename_assignments M cap D) d x y.
Proof.
  apply (eant_formula_truth_transport M classic HM cap D slots stride values truths c w n B vlength tlength k
    Hvalues Htruths Hsuccessor Hcapacity (eant_rename_assignments M cap D) eapt_rename_variable r).
  - exists eant_rename_assignments_template, (enc_values M [cap;D]).
    split; [exact eant_rename_assignments_delta0|apply (eant_rename_assignments_template_denote M classic HM)].
  - intros depth next left right E H. exact (proj1 (eant_rename_assignments_depth_proper M classic HM
      cap D depth next left right E) H).
  - intros depth next left right value left' right' Hnext HE Hvalue HL HR.
    exact (eant_rename_assignments_push M classic HM cap D slots stride k Hslots Hsuccessor Hcapacity
      depth next left right left' right' value Hnext HE Hvalue HL HR).
  - intros depth i out H. apply (eant_rename_variable_denote M classic HM) in H
      as [[_ Hvar]|[_ [j [_ Hvar]]]]; eapply eas_h_var_typed; eassumption.
  - intros. eapply eant_rename_values; eassumption.
Qed.

Theorem eant_rename_truth_at r d x y left right :
  eant_formula_transform M eapt_rename_variable r d x y -> er_order M x cap -> er_order M y cap ->
  ecs_assignment M left D slots -> ecs_assignment M right D slots ->
  ~er_order M stride left -> ~er_order M stride right -> eant_rename_assignments M cap D d left right ->
  (ecs_truth M truths stride x left <-> ecs_truth M truths stride y right).
Proof.
  intros HG Hxc Hyc Hleft Hright Hl Hr HE.
  exact (proj2 (eant_rename_truth r d x y HG) Hxc Hyc left right
    (ecs_strict_weak M classic HM left stride Hl) (ecs_strict_weak M classic HM right stride Hr)
    Hl Hr Hleft Hright HE).
Qed.

Theorem eant_rename_zero_truth r x y assignment value updated :
  eant_formula_transform M eapt_rename_variable r z x y -> er_order M x cap -> er_order M y cap ->
  ecs_assignment M assignment D slots -> ~er_order M stride assignment -> ~er_order M D value ->
  ecs_truncated_push M assignment D stride value updated ->
  (ecs_truth M truths stride x assignment <-> ecs_truth M truths stride y updated).
Proof.
  intros HG Hxc Hyc HA Ha Hvalue Hpush.
  apply (eant_rename_truth_at r z x y assignment updated HG Hxc Hyc HA).
  - exact (ecs_truncated_push_assignment M classic HM assignment D stride value updated k slots
      Hsuccessor Hcapacity HA Hvalue Hpush).
  - exact Ha.
  - exact (ecs_truncated_push_bound M classic HM assignment D stride value updated k Hcapacity Hvalue Hpush).
  - exact (eant_rename_assignments_zero M classic HM cap D slots stride k Hslots Hsuccessor Hcapacity
      z assignment updated value Hz Hvalue Hpush).
Qed.

Theorem eant_rename_one_truth r unit x y base outer direct inner subset value :
  er_successor M z unit -> eant_formula_transform M eapt_rename_variable r unit x y ->
  er_order M x cap -> er_order M y cap -> ecs_assignment M base D slots ->
  ~er_order M stride base -> ~er_order M D subset -> ~er_order M D value ->
  ecs_truncated_push M base D stride subset outer ->
  ecs_truncated_push M base D stride value direct -> ecs_truncated_push M outer D stride value inner ->
  (ecs_truth M truths stride x direct <-> ecs_truth M truths stride y inner).
Proof.
  intros Hunit HG Hxc Hyc HA Ha Hsubset Hvalue Houter Hdirect Hinner.
  pose proof (ecs_truncated_push_assignment M classic HM base D stride subset outer k slots
    Hsuccessor Hcapacity HA Hsubset Houter) as HouterA.
  apply (eant_rename_truth_at r unit x y direct inner HG Hxc Hyc).
  - exact (ecs_truncated_push_assignment M classic HM base D stride value direct k slots
      Hsuccessor Hcapacity HA Hvalue Hdirect).
  - exact (ecs_truncated_push_assignment M classic HM outer D stride value inner k slots
      Hsuccessor Hcapacity HouterA Hvalue Hinner).
  - exact (ecs_truncated_push_bound M classic HM base D stride value direct k Hcapacity Hvalue Hdirect).
  - exact (ecs_truncated_push_bound M classic HM outer D stride value inner k Hcapacity Hvalue Hinner).
  - exact (eant_rename_assignments_one M classic HM cap D slots stride k Hslots Hsuccessor Hcapacity
      z unit base outer direct inner subset value Hz Hunit Hsubset Hvalue Houter Hdirect Hinner).
Qed.

End Renaming.
Print Assumptions eant_rename_truth.
Print Assumptions eant_rename_zero_truth.
Print Assumptions eant_rename_one_truth.
