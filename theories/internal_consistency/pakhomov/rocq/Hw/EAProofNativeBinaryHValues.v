(** The fixed bound-variable values used by the H axiom contexts. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeFieldSemantics EANativeTowerSemantics EAAckermannBits EAAckermannNumerals
  EAAckermannVBarSemantics EAAckermannVBarExistence
  EAProofSyntaxHConstructors EAProofNativePatterns EAProofNativeAtomsVariable
  EAProofNativeFixedSyntax EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping
  EAProofNativeContextValues EAProofNativeValueSelection EAProofNativeTransformValueTransport
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionTerms
  EACodedSatisfactionMixedContexts EACodedSatisfactionTruncationSemantics
  EACodedSatisfactionTruncation EACodedSatisfactionTruncationLaws.
Import ListNotations.
Unset Implicit Arguments.

Section FixedValues.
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

Theorem eac_fixed_zero_read code assignment x updated :
  eann_fixed_value M (enc_term (Var 0)) code -> er_order M code cap ->
  ~er_order M D x -> ecs_truncated_push M assignment D stride x updated ->
  ecs_value M values D stride code updated x.
Proof.
  intros Hfixed Hcode Hx Hpush.
  pose proof (eann_fixed_variable M classic HM 0 z code Hz Hfixed) as Hvar.
  assert (Hindex : ~er_order M slots z).
  { intro H. apply Hslots. exact (ean_order_transitive M classic HM slots z cap H
      (ean_order_transitive M classic HM z code cap (eana_var_payload_bound M classic HM z code Hvar) Hcode)). }
  exact (ecs_variable_value_from_field M classic HM cap D slots stride values c w n B length Htable code updated z x
    Hcode (ecs_truncated_push_bound M classic HM assignment D stride x updated k Hcapacity Hx Hpush)
    Hvar Hindex Hx (ecs_truncated_push_first M classic HM assignment D stride x updated z Hz Hx Hpush)).
Qed.

Theorem eac_fixed_vh_one_read code assignment x outer y inner value :
  eann_fixed_value M (enc_term (vh (Var 1))) code -> er_order M code cap ->
  ~er_order M D x -> ecs_truncated_push M assignment D stride x outer ->
  ~er_order M D y -> ecs_truncated_push M outer D stride y inner ->
  eav_graph M c w n B x value -> ecs_value M values D stride code inner value.
Proof.
  intros Hfixed Hcode Hx Houter Hy Hinner Hvalue.
  destruct (eann_fixed_total M HM (enc_term (Var 1))) as [v1 H1].
  pose proof (eann_fixed_unary M classic HM eap_vh_pattern (enc_term (Var 1))
    (enc_term (vh (Var 1))) v1 code eq_refl H1 Hfixed) as Hgraph.
  pose proof (eant_vh_child_cap M classic HM v1 code cap Hgraph Hcode) as Hv1cap.
  destruct (er_unary_total M A 0 z) as [unit Hunit].
  assert (Hone : eaa_index_value M 1 unit) by (exists z; auto).
  pose proof (eann_fixed_variable M classic HM 1 unit v1 Hone H1) as Hvar.
  assert (Hindex : ~er_order M slots unit).
  { intro H. apply Hslots. exact (ean_order_transitive M classic HM slots unit cap H
      (ean_order_transitive M classic HM unit v1 cap (eana_var_payload_bound M classic HM unit v1 Hvar) Hv1cap)). }
  pose proof (ecs_truncated_push_bound M classic HM outer D stride y inner k Hcapacity Hy Hinner) as Hinnerbound.
  apply (proj2 (eac_value_vh M classic HM cap D slots stride values c w n B z length code v1 inner value
    Hz Hhead Htrace Htable Hcode Hinnerbound (eann_fixed_term_typed M classic HM (Var 1) v1 eq_refl H1) Hgraph)).
  exists x. split; [exact Hx|]. split; [|exact Hvalue].
  apply (ecs_variable_value_from_field M classic HM cap D slots stride values c w n B length Htable
    v1 inner unit x Hv1cap Hinnerbound Hvar Hindex Hx).
  apply (proj2 (ecs_truncated_push_access M classic HM outer D stride y inner k slots z unit x
    Hkslots Hcapacity Hunit Hindex Hy Hinner)).
  exact (ecs_truncated_push_first M classic HM assignment D stride x outer z Hz Hx Houter).
Qed.

End FixedValues.

Section AtomicValues.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eac_known_vh_atomic D stride values c w n B t u assignment a b v :
  ~er_order M D a -> ~er_order M D b -> ~er_order M D v ->
  ecs_value M values D stride t assignment a -> ecs_value M values D stride u assignment b ->
  eav_graph M c w n B a v ->
  (eac_atomic_value M true D (fun s x => ecs_value M values D stride u s x)
    (eac_vh_value M D c w n B (fun s x => ecs_value M values D stride t s x)) assignment <->
    eaa_member M b v).
Proof.
  intros Ha Hb Hv Hta Hub Hgraph. split.
  - intros [b' [v' [Hb' [Hv' [Hub' [[a' [Ha' [Hta' Hgraph']]] Hmember]]]]]].
    pose proof (ecs_value_unique M classic HM values D stride u assignment b' b Hub' Hub) as Eb.
    pose proof (ecs_value_unique M classic HM values D stride t assignment a' a Hta' Hta) as Ea.
    pose proof (proj1 (eav_graph_proper M HM c w n B a' a v' v' Ea (er_eq_refl M A v')) Hgraph') as Hgraph''.
    exact (proj1 (eaa_member_proper M classic HM b' b v' v Eb
      (eav_graph_unique M classic HM c w n B a v' v Hgraph'' Hgraph)) Hmember).
  - intro Hmember. exists b,v. split; [exact Hb|]. split; [exact Hv|]. split; [exact Hub|].
    split; [exists a; auto|exact Hmember].
Qed.

End AtomicValues.
Print Assumptions eac_fixed_zero_read.
Print Assumptions eac_fixed_vh_one_read.
Print Assumptions eac_known_vh_atomic.
