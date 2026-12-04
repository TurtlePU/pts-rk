(** Concrete one- and two-binder lift laws for truncated packed assignments.
    Only the live target variable index must fit; saturated assignments work. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeFieldSemantics EANativeTowerSemantics EAAckermannNumerals
  EAProofNativeSyntaxTyping EAProofNativeTransformGraph EAProofNativeTransformValueTransport
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionTerms
  EACodedSatisfactionTruncationSemantics EACodedSatisfactionTruncation
  EACodedSatisfactionTruncationLaws.
Unset Implicit Arguments.

Section PushValues.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Variables cap D slots stride values c w n B z length k : er_carrier M.
Hypothesis Hz : er_zero M z.
Hypothesis Hhead : ean_field M c w z D.
Hypothesis Htrace : ent_tower_trace M c w n B.
Hypothesis Htable : ecs_term_table M cap D slots stride c w n B length values.
Hypothesis Hslots : ~er_order M slots cap.
Hypothesis Hkslots : er_successor M k slots.
Hypothesis Hcapacity : ecs_capacity M D k stride.

Lemma eant_live_below_slots i : er_order M i cap -> ~er_order M slots i.
Proof. intros Hi Hbad. exact (Hslots (ean_order_transitive M classic HM slots i cap Hbad Hi)). Qed.

Theorem eant_one_push_fields unit left right x : eaa_index_value M 1 unit ->
  ~er_order M D x -> ecs_truncated_push M left D stride x right ->
  forall i j v, er_order M j cap -> er_addition M i unit j ->
    (ean_field M left D i v <-> ean_field M right D j v).
Proof.
  intros Hunit Hx Hpush i j v Hj Hij.
  destruct (eaa_index_span_add M classic HM 1 unit i j Hunit Hij) as [si [Hsi Esi]].
  assert (Hs : er_successor M i j).
  { exact (proj1 (er_unary_proper M A 0 i i si j (er_eq_refl M A i) Esi) Hsi). }
  symmetry. exact (ecs_truncated_push_access M classic HM left D stride x right k slots i j v
    Hkslots Hcapacity Hs (eant_live_below_slots j Hj) Hx Hpush).
Qed.

Theorem eant_two_push_fields two left middle right x y : eaa_index_value M 2 two ->
  ~er_order M D x -> ecs_truncated_push M left D stride x middle ->
  ~er_order M D y -> ecs_truncated_push M middle D stride y right ->
  forall i j v, er_order M j cap -> er_addition M i two j ->
    (ean_field M left D i v <-> ean_field M right D j v).
Proof.
  intros Htwo Hx Hfirst Hy Hsecond i j v Hj Hij.
  destruct (eaa_index_span_add M classic HM 2 two i j Htwo Hij) as [si [Hsi [sj [Hsj Esj]]]].
  assert (Hs : er_successor M si j).
  { exact (proj1 (er_unary_proper M A 0 si si sj j (er_eq_refl M A si) Esj) Hsj). }
  assert (Hsi_cap : er_order M si cap).
  { exact (ean_order_transitive M classic HM si j cap (ean_successor_le M classic HM si j Hs) Hj). }
  symmetry. rewrite (ecs_truncated_push_access M classic HM middle D stride y right k slots si j v
    Hkslots Hcapacity Hs (eant_live_below_slots j Hj) Hy Hsecond).
  exact (ecs_truncated_push_access M classic HM left D stride x middle k slots i si v
    Hkslots Hcapacity Hsi (eant_live_below_slots si Hsi_cap) Hx Hfirst).
Qed.

Theorem eant_lift_one_push unit left right x source target : eaa_index_value M 1 unit ->
  ecs_assignment M left D slots -> ~er_order M stride left ->
  ~er_order M D x -> ecs_truncated_push M left D stride x right ->
  eas_h_typed M true source -> eant_lift_graph M unit source target ->
  er_order M source cap -> er_order M target cap ->
  forall v, ecs_value M values D stride source left v <-> ecs_value M values D stride target right v.
Proof.
  intros Hunit Hleft Hl Hx Hpush Hsource Hgraph Hsc Htc.
  apply (eant_lift_graph_values M classic HM cap D slots stride values c w n B z length
    Hz Hhead Htrace Htable Hslots unit left right source target Hleft).
  - exact (ecs_truncated_push_assignment M classic HM left D stride x right k slots Hkslots Hcapacity Hleft Hx Hpush).
  - exact Hl.
  - exact (ecs_truncated_push_bound M classic HM left D stride x right k Hcapacity Hx Hpush).
  - intros i j v Hi Hj Hij. exact (eant_one_push_fields unit left right x Hunit Hx Hpush i j v Hj Hij).
  - exact Hsource.
  - exact Hgraph.
  - exact Hsc.
  - exact Htc.
Qed.

Theorem eant_lift_two_push two left middle right x y source target : eaa_index_value M 2 two ->
  ecs_assignment M left D slots -> ~er_order M stride left ->
  ~er_order M D x -> ecs_truncated_push M left D stride x middle ->
  ~er_order M D y -> ecs_truncated_push M middle D stride y right ->
  eas_h_typed M true source -> eant_lift_graph M two source target ->
  er_order M source cap -> er_order M target cap ->
  forall v, ecs_value M values D stride source left v <-> ecs_value M values D stride target right v.
Proof.
  intros Htwo Hleft Hl Hx Hfirst Hy Hsecond Hsource Hgraph Hsc Htc.
  pose proof (ecs_truncated_push_assignment M classic HM left D stride x middle k slots Hkslots Hcapacity Hleft Hx Hfirst) as Hmiddle.
  apply (eant_lift_graph_values M classic HM cap D slots stride values c w n B z length
    Hz Hhead Htrace Htable Hslots two left right source target Hleft).
  - exact (ecs_truncated_push_assignment M classic HM middle D stride y right k slots Hkslots Hcapacity Hmiddle Hy Hsecond).
  - exact Hl.
  - exact (ecs_truncated_push_bound M classic HM middle D stride y right k Hcapacity Hy Hsecond).
  - intros i j v Hi Hj Hij. exact (eant_two_push_fields two left middle right x y Htwo Hx Hfirst Hy Hsecond i j v Hj Hij).
  - exact Hsource.
  - exact Hgraph.
  - exact Hsc.
  - exact Htc.
Qed.

End PushValues.
Print Assumptions eant_one_push_fields.
Print Assumptions eant_two_push_fields.
Print Assumptions eant_lift_one_push.
Print Assumptions eant_lift_two_push.
