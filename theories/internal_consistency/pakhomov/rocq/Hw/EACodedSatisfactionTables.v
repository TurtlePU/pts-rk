(** An actual whole Boolean table satisfying the literal coded H truth
    recurrence. Both the code bound and assignment bound may be nonstandard.
    The supplied term-value table is an explicit parameter; proving that it
    evaluates typed terms, and parsing determinacy, are separate obligations. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeCodingSyntax EACodedSatisfactionRowsSyntax
  EACodedSatisfactionAccess EACodedSatisfactionAddressBounds
  EACodedSatisfactionRecursionSemantics EACodedSatisfactionRecursion
  EACodedSatisfactionTablesSyntax EACodedSatisfactionTablesSemantics.
Import ListNotations.
Unset Implicit Arguments.

Definition ecs_truth_table M cap D stride values length table :=
  enc_exp_fits M table length /\
  forall code assignment, er_order M code cap -> ~ er_order M stride assignment ->
    (ecs_truth M table stride code assignment <->
     ecs_local_truth M cap D stride values table code assignment).

Section Tables.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem ecs_truth_table_of_recursion cap D stride values scap length table :
  er_successor M cap scap -> er_multiplication M scap stride length ->
  ecs_recursion M ecs_truth_step_template (enc_values M [cap;D;stride;values]) length table ->
  ecs_truth_table M cap D stride values length table.
Proof.
  intros Hcap Hlength [Hfit Hrec]. split; [exact Hfit|]. intros code assignment Hcode Hassignment.
  destruct (ecs_address_total M HM stride code assignment) as [index Hindex].
  rewrite (ecs_truth_at M classic HM table stride code assignment index Hindex).
  assert (Hstrict : ~er_order M scap code).
  { intro H. apply (ean_successor_strict M classic HM cap scap Hcap).
    exact (ean_order_transitive M classic HM scap code cap H Hcode). }
  rewrite (Hrec index (ecs_address_bound M classic HM stride code assignment index scap length
    Hindex Hlength Hassignment Hstrict)), (ecs_truth_step_denote M classic HM),
    (ecs_truth_step_at M classic HM cap D stride values table code assignment index Hcode Hassignment Hindex).
  reflexivity.
Qed.

Theorem ecs_truth_table_exists cap D stride values scap length :
  er_successor M cap scap -> er_multiplication M scap stride length ->
  exists table, ecs_truth_table M cap D stride values length table.
Proof.
  intros Hcap Hlength.
  destruct (ecs_causal_table_exists M classic HM ecs_truth_step_template
    (enc_values M [cap;D;stride;values]) length ecs_truth_step_delta0
    (ecs_truth_step_causal M classic HM cap D stride values)) as [table Htable].
  exists table. exact (ecs_truth_table_of_recursion cap D stride values scap length table Hcap Hlength Htable).
Qed.

Theorem ecs_truth_table_total cap D stride values :
  exists scap length table, er_successor M cap scap /\ er_multiplication M scap stride length /\
    ecs_truth_table M cap D stride values length table.
Proof.
  destruct (er_unary_total M A 0 cap) as [scap Hcap],
    (er_binary_total M A 1 scap stride) as [length Hlength].
  destruct (ecs_truth_table_exists cap D stride values scap length Hcap Hlength) as [table Htable].
  exists scap,length,table. auto.
Qed.

End Tables.

Print Assumptions ecs_truth_table_of_recursion.
Print Assumptions ecs_truth_table_exists.
Print Assumptions ecs_truth_table_total.
