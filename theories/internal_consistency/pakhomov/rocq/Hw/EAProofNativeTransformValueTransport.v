(** Native value-table agreement for exact term transformation graphs.
    All structural induction uses the explicitly bounded value invariant. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeCodingAlgebra EANativeFieldSemantics EANativeFields EANativeTowerSemantics
  EAAckermannVBarSemantics EAProofSyntaxPatterns EAProofSyntaxHConstructors
  EAProofSyntaxTransformTermInstances EAProofNativePatterns EAProofNativeSyntaxPatterns
  EAProofNativeSyntaxTyping EAProofNativeSyntaxViews EAProofNativeContextPatterns
  EAProofNativeAtomsVariable EAProofNativeTransformValues EAProofNativeTransformGraph
  EAProofNativeTransformVariable EAProofNativeTransformElimination EAProofNativeTransformValueSyntax
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionConstructorValues
  EACodedSatisfactionTermRows EACodedSatisfactionTerms EACodedSatisfactionTermLaws.
Import ListNotations.
Unset Implicit Arguments.

Section ChildTyping.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eant_vh_child_typed child code : eas_h_typed M true code ->
  eas_unary_graph M eap_vh_pattern child code -> eas_h_typed M true child.
Proof.
  intros Htyped Hgraph.
  destruct (eas_h_term_view M classic HM code Htyped) as [(i & Hi & Hvar)|(a & Ha & Hta & Hvh)].
  - exfalso. exact (ecs_var_vh_disjoint M classic HM i child code Hvar Hgraph).
  - exact (proj1 (eas_h_typed_proper M HM true a child
      (ecs_unary_graph_injective M classic HM [Atom 2;Atom 0] a child code Hvh Hgraph)) Hta).
Qed.

Lemma eant_vh_child_cap child code cap : eas_unary_graph M eap_vh_pattern child code ->
  er_order M code cap -> er_order M child cap.
Proof.
  intros Hgraph Hcap. eapply (ecs_term_child_cap M classic HM child code cap); [|exact Hcap].
  eapply (eas_unary_child_strict M classic HM); [right; apply EAWCodeRight, EAWCodeHere|exact Hgraph].
Qed.

End ChildTyping.

Section Transport.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Variables cap D slots stride values c w n B z length : er_carrier M.
Hypothesis Hz : er_zero M z.
Hypothesis Hhead : ean_field M c w z D.
Hypothesis Htrace : ent_tower_trace M c w n B.
Hypothesis Htable : ecs_term_table M cap D slots stride c w n B length values.
Hypothesis Hslots : ~er_order M slots cap.

Theorem eant_term_value_transport R r d left right x y :
  ecs_assignment M left D slots -> ecs_assignment M right D slots ->
  ~er_order M stride left -> ~er_order M stride right ->
  (forall i out, er_order M i cap -> er_order M out cap ->
    eant_variable M R r d i out -> eas_h_typed M true out -> forall v, er_order M v D ->
      (ean_field M left D i v <-> ecs_value M values D stride out right v)) ->
  eas_h_typed M true x -> eas_h_typed M true y ->
  eant_term_transform M R r d x y -> er_order M x cap -> er_order M y cap ->
  forall v, ecs_value M values D stride x left v <-> ecs_value M values D stride y right v.
Proof.
  intros Hleft Hright Hl Hr Hvariable Hx Hy HG Hxc Hyc.
  assert (Hagreement : eant_value_agreement M cap D stride values left right x y).
  { apply (eant_term_transform_eliminate M classic HM R r d
      (eant_value_agreement M cap D stride values left right)); [| | |exact Hx|exact HG].
    - exists eant_value_agreement_formula, (EANativeCodingSyntax.enc_values M [cap;D;stride;values;left;right]).
      split; [exact eant_value_agreement_delta0|]. apply eant_value_agreement_denote; assumption.
    - intros i a b Hvar HR Hac Hbc Htb v Hv.
      rewrite (ecs_term_table_var M classic HM cap D slots stride values c w n B z length a left i v
        Hz Hhead Htrace Htable Hslots Hac Hleft Hl Hvar).
      apply (Hvariable i b); try assumption.
      exact (ean_order_transitive M classic HM i a cap (eana_var_payload_bound M classic HM i a Hvar) Hac).
    - intros a b u v Hta Hsource Htarget IH Huc Hvc Htv value Hvalue.
      pose proof (eant_vh_child_typed M classic HM b v Htv Htarget) as Htb.
      pose proof (eant_vh_child_cap M classic HM a u cap Hsource Huc) as Hac.
      pose proof (eant_vh_child_cap M classic HM b v cap Htarget Hvc) as Hbc.
      rewrite (ecs_term_table_vh M classic HM cap D slots stride values c w n B z length u a left value
        Hz Hhead Htrace Htable Hslots Huc Hleft Hl Hta Hsource),
        (ecs_term_table_vh M classic HM cap D slots stride values c w n B z length v b right value
        Hz Hhead Htrace Htable Hslots Hvc Hright Hr Htb Htarget).
      split; intros [t [Ht [Hread Hgraph]]]; exists t; split; [exact Ht| |exact Ht|]; split; try exact Hgraph.
      + exact (proj1 (IH Hac Hbc Htb t (ecs_strict_weak M classic HM t D Ht)) Hread).
      + exact (proj2 (IH Hac Hbc Htb t (ecs_strict_weak M classic HM t D Ht)) Hread). }
  intro v. split; intro Hvalue.
  - exact (proj1 (Hagreement Hxc Hyc Hy v
      (ecs_strict_weak M classic HM v D (proj1 (proj2 Htable x left v Hxc Hl Hvalue)))) Hvalue).
  - exact (proj2 (Hagreement Hxc Hyc Hy v
      (ecs_strict_weak M classic HM v D (proj1 (proj2 Htable y right v Hyc Hr Hvalue)))) Hvalue).
Qed.

Theorem eant_lift_value_transport r d left right x y :
  ecs_assignment M left D slots -> ecs_assignment M right D slots ->
  ~er_order M stride left -> ~er_order M stride right ->
  (forall i j v, er_order M i cap -> er_order M j cap -> er_addition M i d j ->
    (ean_field M left D i v <-> ean_field M right D j v)) ->
  eas_h_typed M true x -> eant_term_transform M eapt_lift_variable r d x y ->
  er_order M x cap -> er_order M y cap ->
  forall v, ecs_value M values D stride x left v <-> ecs_value M values D stride y right v.
Proof.
  intros Hleft Hright Hl Hr Hagree Hx HG Hxc Hyc.
  apply (eant_term_value_transport eapt_lift_variable r d left right x y Hleft Hright Hl Hr);
    [|exact Hx|exact (eant_lift_transform_preserves_h M classic HM r d x y Hx HG)|exact HG|exact Hxc|exact Hyc].
  intros i out Hi Hout HR _ v Hv.
  apply (eant_lift_variable_denote M classic HM) in HR as [j [Hij Hvar]].
  rewrite (ecs_term_table_var M classic HM cap D slots stride values c w n B z length out right j v
    Hz Hhead Htrace Htable Hslots Hout Hright Hr Hvar).
  apply (Hagree i j v Hi); [|exact Hij].
  exact (ean_order_transitive M classic HM j out cap (eana_var_payload_bound M classic HM j out Hvar) Hout).
Qed.

Theorem eant_lift_graph_values d left right x y :
  ecs_assignment M left D slots -> ecs_assignment M right D slots ->
  ~er_order M stride left -> ~er_order M stride right ->
  (forall i j v, er_order M i cap -> er_order M j cap -> er_addition M i d j ->
    (ean_field M left D i v <-> ean_field M right D j v)) ->
  eas_h_typed M true x -> eant_lift_graph M d x y -> er_order M x cap -> er_order M y cap ->
  forall v, ecs_value M values D stride x left v <-> ecs_value M values D stride y right v.
Proof.
  intros Hleft Hright Hl Hr Hagree Hx [zz [_ HG]] Hxc Hyc.
  exact (eant_lift_value_transport zz d left right x y Hleft Hright Hl Hr Hagree Hx HG Hxc Hyc).
Qed.

Theorem eant_rename_value_transport r d left right x y :
  ecs_assignment M left D slots -> ecs_assignment M right D slots ->
  ~er_order M stride left -> ~er_order M stride right ->
  (forall i v, er_order M i cap -> ~er_order M d i ->
    (ean_field M left D i v <-> ean_field M right D i v)) ->
  (forall i j v, er_order M i cap -> er_order M j cap -> er_order M d i -> er_successor M i j ->
    (ean_field M left D i v <-> ean_field M right D j v)) ->
  eas_h_typed M true x -> eant_term_transform M eapt_rename_variable r d x y ->
  er_order M x cap -> er_order M y cap ->
  forall v, ecs_value M values D stride x left v <-> ecs_value M values D stride y right v.
Proof.
  intros Hleft Hright Hl Hr Hbelow Habove Hx HG Hxc Hyc.
  apply (eant_term_value_transport eapt_rename_variable r d left right x y Hleft Hright Hl Hr);
    [|exact Hx|exact (eant_rename_transform_preserves_h M classic HM r d x y Hx HG)|exact HG|exact Hxc|exact Hyc].
  intros i out Hi Hout HR _ v Hv.
  apply (eant_rename_variable_denote M classic HM) in HR as [[Hid Hvar]|[Hdi [j [Hij Hvar]]]].
  - rewrite (ecs_term_table_var M classic HM cap D slots stride values c w n B z length out right i v
      Hz Hhead Htrace Htable Hslots Hout Hright Hr Hvar). exact (Hbelow i v Hi Hid).
  - rewrite (ecs_term_table_var M classic HM cap D slots stride values c w n B z length out right j v
      Hz Hhead Htrace Htable Hslots Hout Hright Hr Hvar).
    apply (Habove i j v Hi); try assumption.
    exact (ean_order_transitive M classic HM j out cap (eana_var_payload_bound M classic HM j out Hvar) Hout).
Qed.

End Transport.
Print Assumptions eant_term_value_transport.
Print Assumptions eant_lift_graph_values.
Print Assumptions eant_rename_value_transport.
