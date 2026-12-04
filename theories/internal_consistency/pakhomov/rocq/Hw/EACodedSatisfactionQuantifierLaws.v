(** Choice-free universal-quantifier semantics and native generalization.
    Every satisfying update witness is interchangeable by proved recoder
    functionality, and the update preserves the fixed assignment capacity. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EAProofSyntaxHConstructors EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionConstructorValues
  EACodedSatisfactionTables EACodedSatisfactionTruthLaws
  EACodedSatisfactionTruncationSemantics EACodedSatisfactionTruncation EACodedSatisfactionTruncationLaws.
Unset Implicit Arguments.

Section Quantifiers.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem ecs_truth_table_all cap D stride values truths length k child code assignment :
  ecs_truth_table M cap D stride values length truths -> er_order M code cap -> ~er_order M stride assignment ->
  ecs_capacity M D k stride -> eas_h_typed M false child -> eas_unary_graph M eap_all_pattern child code ->
  (ecs_truth M truths stride code assignment <-> forall x, ~er_order M D x -> forall b,
    ecs_truncated_push M assignment D stride x b -> ecs_truth M truths stride child b).
Proof.
  intros Htable Hcode Ha Hcap Hchild Hg.
  rewrite (ecs_truth_table_all_exists M classic HM cap D stride values truths length child code assignment
    Htable Hcode Ha Hchild Hg). split.
  - intros H x Hx b Hpush. destruct (H x Hx) as [b' [Hb' [Hpush' Htruth]]].
    exact (proj1 (ecs_truth_proper M classic HM truths stride child child b' b
      (er_eq_refl M A child) (ecs_truncated_push_unique M classic HM assignment D stride x b' b Hx Hpush' Hpush)) Htruth).
  - intros H x Hx. destruct (ecs_truncated_push_total M classic HM assignment D stride x k Hcap Hx) as [b [Hb Hpush]].
    exists b. split; [exact Hb|]. split; [exact Hpush|exact (H x Hx b Hpush)].
Qed.

Theorem ecs_truth_table_all_specialize cap D stride values truths length k child code assignment x b :
  ecs_truth_table M cap D stride values length truths -> er_order M code cap -> ~er_order M stride assignment ->
  ecs_capacity M D k stride -> eas_h_typed M false child -> eas_unary_graph M eap_all_pattern child code ->
  ecs_truth M truths stride code assignment -> ~er_order M D x ->
  ecs_truncated_push M assignment D stride x b -> ecs_truth M truths stride child b.
Proof.
  intros Htable Hcode Ha Hcap Hchild Hg Htruth Hx Hpush.
  exact (proj1 (ecs_truth_table_all cap D stride values truths length k child code assignment
    Htable Hcode Ha Hcap Hchild Hg) Htruth x Hx b Hpush).
Qed.

Theorem ecs_truth_table_generalize cap D stride values truths length k slots child code assignment :
  ecs_truth_table M cap D stride values length truths -> er_order M code cap -> ~er_order M stride assignment ->
  er_successor M k slots -> ecs_capacity M D k stride -> ecs_assignment M assignment D slots ->
  eas_h_typed M false child -> eas_unary_graph M eap_all_pattern child code ->
  (forall b, ~er_order M stride b -> ecs_assignment M b D slots -> ecs_truth M truths stride child b) ->
  ecs_truth M truths stride code assignment.
Proof.
  intros Htable Hcode Ha Hslots Hcap HA Hchild Hg Hvalid.
  apply (proj2 (ecs_truth_table_all cap D stride values truths length k child code assignment
    Htable Hcode Ha Hcap Hchild Hg)). intros x Hx b Hpush. apply Hvalid.
  - exact (ecs_truncated_push_bound M classic HM assignment D stride x b k Hcap Hx Hpush).
  - exact (ecs_truncated_push_assignment M classic HM assignment D stride x b k slots Hslots Hcap HA Hx Hpush).
Qed.

End Quantifiers.

Print Assumptions ecs_truth_table_all.
Print Assumptions ecs_truth_table_all_specialize.
Print Assumptions ecs_truth_table_generalize.
