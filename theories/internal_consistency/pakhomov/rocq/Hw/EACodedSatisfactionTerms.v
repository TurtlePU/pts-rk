(** Whole native term-value tables. Typed, bounded local rows are selected
    whenever one exists; the explicit zero completion handles all other
    numeric inputs. No parsed-syntax soundness is asserted by existence. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeCodingSyntax EANativeFieldSemantics EANativeFields
  EACodedSatisfactionAccess EACodedSatisfactionAddressBounds
  EACodedSatisfactionFunctionSemantics EACodedSatisfactionFunctionRecursion
  EACodedSatisfactionTermLocality EACodedSatisfactionTermsSyntax EACodedSatisfactionTermsSemantics.
Import ListNotations.
Unset Implicit Arguments.

Definition ecs_completed_term M cap D slots stride table c w n B code assignment value :=
  ecs_local_term M cap D slots stride table c w n B code assignment value \/
  (er_zero M value /\ forall u, ~ecs_local_term M cap D slots stride table c w n B code assignment u).
Definition ecs_term_table M cap D slots stride c w n B length table :=
  ean_sequence_bound M table D length /\
  forall code assignment value, er_order M code cap -> ~er_order M stride assignment ->
    ecs_value M table D stride code assignment value -> ~er_order M D value /\
      ecs_completed_term M cap D slots stride table c w n B code assignment value.

Section Tables.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ecs_term_choice_at cap D slots stride c w n B table code a index value :
  er_order M code cap -> ~er_order M stride a -> ecs_address M stride code a index ->
  (ecs_term_choice M cap D slots stride c w n B index table value <->
   ecs_completed_term M cap D slots stride table c w n B code a value).
Proof.
  intros Hcode Ha Haddress. unfold ecs_term_choice, ecs_completed_term.
  rewrite (ecs_term_candidate_at M classic HM cap D slots stride c w n B table code a index value Hcode Ha Haddress).
  assert (E : (forall u, ~ecs_term_candidate M cap D slots stride c w n B index table u) <->
    (forall u, ~ecs_local_term M cap D slots stride table c w n B code a u)).
  { split; intros H u Hu; apply (H u).
    - exact (proj2 (ecs_term_candidate_at M classic HM cap D slots stride c w n B table code a index u Hcode Ha Haddress) Hu).
    - exact (proj1 (ecs_term_candidate_at M classic HM cap D slots stride c w n B table code a index u Hcode Ha Haddress) Hu). }
  now rewrite E.
Qed.

Theorem ecs_term_table_of_recursion cap D slots stride c w n B scap length table :
  er_successor M cap scap -> er_multiplication M scap stride length ->
  ecs_function_table M ecs_term_choice_template (enc_values M [cap;D;slots;stride;c;w;n;B]) D length table ->
  ecs_term_table M cap D slots stride c w n B length table.
Proof.
  intros Hcap Hlength Htable. split; [exact (proj1 Htable)|]. intros code assignment value Hcode Ha Hvalue.
  destruct (ecs_address_total M HM stride code assignment) as [index Hindex].
  assert (Hstrict : ~er_order M scap code).
  { intro H. apply (ean_successor_strict M classic HM cap scap Hcap).
    exact (ean_order_transitive M classic HM scap code cap H Hcode). }
  pose proof (ecs_address_bound M classic HM stride code assignment index scap length Hindex Hlength Ha Hstrict) as Hi.
  pose proof (proj1 (ecs_value_at M classic HM table D stride code assignment value index Hindex) Hvalue) as Hfield.
  destruct (ecs_function_table_access M classic HM ecs_term_choice_template
    (enc_values M [cap;D;slots;stride;c;w;n;B]) D length table index value Htable Hi Hfield) as [Hv HR].
  split; [exact Hv|]. apply (proj1 (ecs_term_choice_at cap D slots stride c w n B table code assignment index value Hcode Ha Hindex)).
  exact (proj1 (ecs_term_choice_denote M classic HM cap D slots stride c w n B index table value) HR).
Qed.

Theorem ecs_term_table_exists cap D slots stride c w n B z scap length :
  er_zero M z -> ~er_order M D z -> er_successor M cap scap -> er_multiplication M scap stride length ->
  exists table, ecs_term_table M cap D slots stride c w n B length table.
Proof.
  intros Hz HD Hcap Hlength.
  destruct (ecs_causal_function_table_exists M classic HM ecs_term_choice_template
    (enc_values M [cap;D;slots;stride;c;w;n;B]) D length ecs_term_choice_delta0
    (ecs_term_choice_causal M classic HM cap D slots stride c w n B)
    (ecs_term_choice_total M classic HM cap D slots stride c w n B z Hz HD)) as [table Htable].
  exists table. exact (ecs_term_table_of_recursion cap D slots stride c w n B scap length table Hcap Hlength Htable).
Qed.

Theorem ecs_term_table_values cap D slots stride c w n B length table code assignment :
  ecs_term_table M cap D slots stride c w n B length table ->
  er_order M code cap -> ~er_order M stride assignment ->
  exists value, ~er_order M D value /\ ecs_value M table D stride code assignment value /\
    ecs_completed_term M cap D slots stride table c w n B code assignment value.
Proof.
  intros [_ Htable] Hcode Ha. destruct (ecs_address_total M HM stride code assignment) as [i Hi].
  destruct (ean_field_total M classic HM table D i) as [v [_ Hv]].
  assert (Hvalue : ecs_value M table D stride code assignment v) by (exists i; auto).
  destruct (Htable code assignment v Hcode Ha Hvalue) as [Hbound HR]. exists v. auto.
Qed.

Theorem ecs_term_table_row cap D slots stride c w n B length table code assignment value :
  ecs_term_table M cap D slots stride c w n B length table -> er_order M code cap ->
  ~er_order M stride assignment -> ecs_value M table D stride code assignment value ->
  (exists u, ecs_local_term M cap D slots stride table c w n B code assignment u) ->
  ecs_local_term M cap D slots stride table c w n B code assignment value.
Proof.
  intros [_ Htable] Hcode Ha Hv [u Hu]. destruct (Htable code assignment value Hcode Ha Hv) as [_ [H|[_ Hnone]]].
  - exact H.
  - exfalso. exact (Hnone u Hu).
Qed.

End Tables.

Print Assumptions ecs_term_table_exists.
Print Assumptions ecs_term_table_values.
Print Assumptions ecs_term_table_row.
