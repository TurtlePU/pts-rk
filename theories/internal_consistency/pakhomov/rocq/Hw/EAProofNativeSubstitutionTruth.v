(** Uniform coded subst0 truth for arbitrary raw replacement codes.  A
    replacement which is used in an H result is H-typed by proved inverse
    lifting; an erased foreign replacement keeps its completed-table value. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeCodingSyntax EANativeFieldSemantics EANativeFields EANativeTowerSemantics
  EAProofSyntaxTransformTermInstances EAProofSyntaxTransformSubstitution
  EAProofNativeSyntaxTyping EAProofNativeAtomsVariable EAProofNativeTransformValues
  EAProofNativeTransformGraph EAProofNativeTransformVariable EAProofNativeTransformFormulaGraph
  EAProofNativeTransformElimination EAProofNativeTransformInverseElimination
  EAProofNativeTransformValueTransport EAProofNativeTransformTargetPrefix
  EAProofNativeTransformAssignments EAProofNativeLiftAssignments EAProofNativeSubstitutionAssignments
  EAProofNativeTransformTruthInduction EAProofNativeTransformBothTruth
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionTerms
  EACodedSatisfactionTermLaws EACodedSatisfactionTables EACodedSatisfactionTruncationSemantics
  EACodedSatisfactionTruncation EACodedSatisfactionTruncationLaws.
Import ListNotations.
Unset Implicit Arguments.

Section Substitution.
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

Theorem eant_lift_assigned_values d x y base right : eas_h_typed M true x ->
  eant_lift_graph M d x y -> er_order M x cap -> er_order M y cap ->
  ecs_assignment M base D slots -> ecs_assignment M right D slots ->
  ~er_order M stride base -> ~er_order M stride right -> eant_lift_assignments M cap D d base right ->
  forall v, ecs_value M values D stride x base v <-> ecs_value M values D stride y right v.
Proof.
  intros Hx [zz [_ HG]] Hxc Hyc Hbase Hright Hb Hr Hagree.
  apply (eant_term_value_transport M classic HM cap D slots stride values c w n B z vlength
    Hz Hhead Htrace Hvalues Hslots eapt_lift_variable zz d base right x y Hbase Hright Hb Hr);
    [|exact Hx|exact (eant_lift_transform_preserves_h M classic HM zz d x y Hx HG)|exact HG|exact Hxc|exact Hyc].
  intros i out Hi Hout HR _ v Hv.
  apply (eant_lift_variable_denote M classic HM) in HR as [j [Hij Hvar]].
  rewrite (ecs_term_table_var M classic HM cap D slots stride values c w n B z vlength out right j v
    Hz Hhead Htrace Hvalues Hslots Hout Hright Hr Hvar).
  exact (Hagree i j v Hi
    (ean_order_transitive M classic HM j out cap (eana_var_payload_bound M classic HM j out Hvar) Hout) Hv Hij).
Qed.

Theorem eant_substitution_values replacement base d x y left right :
  er_order M replacement cap -> ecs_assignment M base D slots -> ~er_order M stride base ->
  eas_h_typed M true x -> eas_h_typed M true y ->
  eant_term_transform M eapt_subst_variable replacement d x y -> er_order M x cap -> er_order M y cap ->
  ecs_assignment M left D slots -> ecs_assignment M right D slots ->
  ~er_order M stride left -> ~er_order M stride right ->
  eant_substitution_assignments M cap D stride values replacement base d left right ->
  forall v, ecs_value M values D stride x left v <-> ecs_value M values D stride y right v.
Proof.
  intros Hreplacement Hbase Hb Hx Hy HG Hxc Hyc Hleft Hright Hl Hr [[Hlow Hhigh] [Hfield Hlift]].
  apply (eant_term_value_transport M classic HM cap D slots stride values c w n B z vlength
    Hz Hhead Htrace Hvalues Hslots eapt_subst_variable replacement d left right x y Hleft Hright Hl Hr);
    [|exact Hx|exact Hy|exact HG|exact Hxc|exact Hyc].
  intros i out Hi Hout HR Htyped v Hv.
  apply (eant_subst_variable_denote M classic HM) in HR as [[Hbelow Hvar]|[[Eid HGout]|[j [Hji [Hsucc [Habove Hvar]]]]]].
  - rewrite (ecs_term_table_var M classic HM cap D slots stride values c w n B z vlength out right i v
      Hz Hhead Htrace Hvalues Hslots Hout Hright Hr Hvar). symmetry. exact (Hlow i v Hi Hv Hbelow).
  - assert (Hd : er_order M d cap).
    { exact (proj1 (er_order_proper M A i d cap cap Eid (er_eq_refl M A cap)) Hi). }
    rewrite (ean_field_proper M classic A left left D D i d v v
      (er_eq_refl M A left) (er_eq_refl M A D) Eid (er_eq_refl M A v)), (Hfield Hd v Hv).
    exact (eant_lift_assigned_values d replacement out base right
      (eant_lift_reflects_h M classic HM d replacement out Htyped HGout) HGout Hreplacement Hout
      Hbase Hright Hb Hr Hlift v).
  - rewrite (ecs_term_table_var M classic HM cap D slots stride values c w n B z vlength out right j v
      Hz Hhead Htrace Hvalues Hslots Hout Hright Hr Hvar). symmetry.
    exact (Hhigh j i v (ean_order_transitive M classic HM j i cap Hji Hi) Hi Hv Habove Hsucc).
Qed.

Theorem eant_substitution_truth replacement base d x y :
  er_order M replacement cap -> ecs_assignment M base D slots -> ~er_order M stride base ->
  eant_formula_transform M eapt_subst_variable replacement d x y -> eas_h_typed M false y ->
  eanf_truth_agreement M cap D slots stride truths
    (eant_substitution_assignments M cap D stride values replacement base) d x y.
Proof.
  intros Hreplacement Hbase Hb.
  apply (eant_formula_both_truth_transport M classic HM cap D slots stride values truths c w n B vlength tlength k
    Hvalues Htruths Hsuccessor Hcapacity
    (eant_substitution_assignments M cap D stride values replacement base) eapt_subst_variable replacement).
  - exact (eant_substitution_assignments_witness M classic HM cap D stride values replacement base).
  - intros depth next left right E HE. exact (proj1 (eant_substitution_assignments_depth_proper M classic HM
      cap D stride values replacement base depth next left right E) HE).
  - intros depth next left right value left' right' Hnext HE Hvalue HL HR.
    exact (eant_substitution_assignments_push M classic HM cap D slots stride k Hslots Hsuccessor Hcapacity
      values replacement base depth next left right left' right' value Hnext HE Hvalue HL HR).
  - intros W depth h source out Hh HG. exact (eant_subst_target_compare M classic HM W replacement depth h source out Hh HG).
  - intros depth source target left right Hsource Htarget HG Hsc Htc Hleft Hright Hl Hr HE value.
    exact (eant_substitution_values replacement base depth source target left right
      Hreplacement Hbase Hb Hsource Htarget HG Hsc Htc Hleft Hright Hl Hr HE value).
Qed.

Theorem eant_substitution_zero_truth replacement source target base value updated :
  er_order M replacement cap -> ecs_assignment M base D slots -> ~er_order M stride base ->
  eant_formula_transform M eapt_subst_variable replacement z source target -> eas_h_typed M false target ->
  er_order M source cap -> er_order M target cap -> ~er_order M D value ->
  ecs_value M values D stride replacement base value -> ecs_truncated_push M base D stride value updated ->
  (ecs_truth M truths stride source updated <-> ecs_truth M truths stride target base).
Proof.
  intros Hreplacement Hbase Hb HG Htarget Hsourcecap Htargetcap Hvalue Hread Hpush.
  pose proof (ecs_truncated_push_bound M classic HM base D stride value updated k Hcapacity Hvalue Hpush) as Hupdated.
  exact (proj2 (eant_substitution_truth replacement base z source target Hreplacement Hbase Hb HG Htarget)
    Hsourcecap Htargetcap updated base
    (ecs_strict_weak M classic HM updated stride Hupdated) (ecs_strict_weak M classic HM base stride Hb)
    Hupdated Hb (ecs_truncated_push_assignment M classic HM base D stride value updated k slots
      Hsuccessor Hcapacity Hbase Hvalue Hpush) Hbase
    (eant_substitution_assignments_zero M classic HM cap D slots stride k Hslots Hsuccessor Hcapacity
      values replacement base z value updated Hz Hvalue Hread Hpush)).
Qed.

End Substitution.
Print Assumptions eant_lift_assigned_values.
Print Assumptions eant_substitution_values.
Print Assumptions eant_substitution_truth.
Print Assumptions eant_substitution_zero_truth.
