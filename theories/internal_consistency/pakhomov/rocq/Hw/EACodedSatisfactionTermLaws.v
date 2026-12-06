(** Actual Var and V-bar equations for the bounded term table.  Typed
    constructor views and native parsing uniqueness remove the zero fallback
    on every valid numerical term, including nonstandard codes. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeFieldSemantics EANativeFields EANativeRecoding EANativeTowerSemantics
  EAAckermannVBarSemantics EAAckermannVBarExistence
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofNativePatterns EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping
  EAProofNativeSyntaxViews EAProofNativeSyntaxDeterminacy EAProofNativeAtomsVariable
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionConstructorValues
  EACodedSatisfactionTermLocality EACodedSatisfactionTermRows EACodedSatisfactionTerms.
Import ListNotations.
Unset Implicit Arguments.

Section Laws.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem ecs_term_row_unique cap D slots stride values c w n B code assignment v u :
  ecs_term_row M cap D slots stride values c w n B code assignment v ->
  ecs_term_row M cap D slots stride values c w n B code assignment u -> er_equality M v u.
Proof.
  intros [_ [Hv|Hv]] [_ [Hu|Hu]].
  - destruct Hv as (i & Hi & His & Hvar & Hv), Hu as (j & Hj & Hjs & Hvar' & Hu).
    pose proof (eas_h_var_injective_values M classic HM i j code Hvar Hvar') as E.
    exact (ean_field_unique M classic HM assignment D i v u Hv
      (enc_field_index M classic HM assignment D j i u (er_eq_sym M A i j E) Hu)).
  - destruct Hv as (i & Hi & His & Hvar & Hv), Hu as (child & Hchild & x & Hx & Hless & Hsmall & [Hvh Htyped] & Hvalue & Hgraph).
    exfalso. exact (ecs_var_vh_disjoint M classic HM i child code Hvar Hvh).
  - destruct Hu as (i & Hi & His & Hvar & Hu), Hv as (child & Hchild & x & Hx & Hless & Hsmall & [Hvh Htyped] & Hvalue & Hgraph).
    exfalso. exact (ecs_var_vh_disjoint M classic HM i child code Hvar Hvh).
  - destruct Hv as (a & Ha & x & Hx & Hca & HxD & [Hga Hta] & Hax & Hxv),
      Hu as (b & Hb & y & Hy & Hcb & HyD & [Hgb Htb] & Hby & Hyu).
    pose proof (ecs_unary_graph_injective M classic HM [Atom 2;Atom 0] a b code Hga Hgb) as Eab.
    pose proof (proj2 (ecs_value_proper M classic HM values D stride a b assignment assignment y y Eab
      (er_eq_refl M A assignment) (er_eq_refl M A y)) Hby) as Hay.
    pose proof (ecs_value_unique M classic HM values D stride a assignment x y Hax Hay) as Exy.
    apply (eav_graph_unique M classic HM c w n B x v u Hxv).
    exact (proj2 (eav_graph_proper M HM c w n B x y u u Exy (er_eq_refl M A u)) Hyu).
Qed.

Lemma ecs_term_child_cap child code cap : ~er_order M code child -> er_order M code cap -> er_order M child cap.
Proof. intros Hchild Hcode. exact (ean_order_transitive M classic HM child code cap
  (ecs_strict_weak M classic HM child code Hchild) Hcode). Qed.

Theorem ecs_typed_term_row_exists cap D slots stride values c w n B z length code assignment :
  er_zero M z -> ean_field M c w z D -> ent_tower_trace M c w n B ->
  ecs_term_table M cap D slots stride c w n B length values ->
  ~er_order M slots cap -> er_order M code cap -> ecs_assignment M assignment D slots ->
  ~er_order M stride assignment -> eas_h_typed M true code ->
  exists value, ecs_term_row M cap D slots stride values c w n B code assignment value.
Proof.
  intros Hz Hhead Htrace Htable Hslots Hcode HA Ha Htyped.
  destruct (eas_h_term_view M classic HM code Htyped) as [(i & Hi & Hvar)|(child & Hless & Hchild & Hvh)].
  - assert (Hicap : er_order M i cap) by (exact (ean_order_transitive M classic HM i code cap Hi Hcode)).
    assert (His : ~er_order M slots i).
    { intro H. exact (Hslots (ean_order_transitive M classic HM slots i cap H Hicap)). }
    destruct (ecs_assignment_access M assignment D slots i HA His) as [v [Hv Hfield]].
    exists v. split; [exact Hv|]. left. exists i. auto.
  - pose proof (ecs_term_child_cap child code cap Hless Hcode) as Hchildcap.
    destruct (ecs_term_table_values M classic HM cap D slots stride c w n B length values child assignment
      Htable Hchildcap Ha) as [x [Hx [Hvalue Hrow]]].
    destruct (eav_graph_total M classic HM c w n B z D x Hz Hhead Htrace Hx) as [v [Hv Hgraph]].
    exists v. split; [exact Hv|]. right. exists child. split; [exact Hchildcap|].
    exists x. split; [exact (ecs_strict_weak M classic HM x D Hx)|]. auto.
Qed.

Theorem ecs_term_table_exact cap D slots stride values c w n B z length code assignment value :
  er_zero M z -> ean_field M c w z D -> ent_tower_trace M c w n B ->
  ecs_term_table M cap D slots stride c w n B length values ->
  ~er_order M slots cap -> er_order M code cap -> ecs_assignment M assignment D slots ->
  ~er_order M stride assignment -> eas_h_typed M true code ->
  (ecs_value M values D stride code assignment value <->
   ecs_term_row M cap D slots stride values c w n B code assignment value).
Proof.
  intros Hz Hhead Htrace Htable Hslots Hcode HA Ha Htyped.
  destruct (ecs_typed_term_row_exists cap D slots stride values c w n B z length code assignment
    Hz Hhead Htrace Htable Hslots Hcode HA Ha Htyped) as [u Hu].
  assert (Hrow : forall v, ecs_value M values D stride code assignment v ->
    ecs_term_row M cap D slots stride values c w n B code assignment v).
  { intros v Hv. apply (proj1 (ecs_term_row_denote M classic HM cap D slots stride values c w n B code assignment v)).
    apply (ecs_term_table_row M cap D slots stride c w n B length values code assignment v
      Htable Hcode Ha Hv). exists u.
    exact (proj2 (ecs_term_row_denote M classic HM cap D slots stride values c w n B code assignment u) Hu). }
  split; [apply Hrow|]. intro Hv.
  destruct (ecs_term_table_values M classic HM cap D slots stride c w n B length values code assignment
    Htable Hcode Ha) as [x [Hx [Hvalue Hcompleted]]].
  exact (proj1 (ecs_value_proper M classic HM values D stride code code assignment assignment x value
    (er_eq_refl M A code) (er_eq_refl M A assignment)
    (ecs_term_row_unique cap D slots stride values c w n B code assignment x value (Hrow x Hvalue) Hv)) Hvalue).
Qed.

Theorem ecs_term_table_var cap D slots stride values c w n B z length code assignment i value :
  er_zero M z -> ean_field M c w z D -> ent_tower_trace M c w n B ->
  ecs_term_table M cap D slots stride c w n B length values ->
  ~er_order M slots cap -> er_order M code cap -> ecs_assignment M assignment D slots ->
  ~er_order M stride assignment -> eas_var_graph M i code ->
  (ecs_value M values D stride code assignment value <-> ean_field M assignment D i value).
Proof.
  intros Hz Hhead Htrace Htable Hslots Hcode HA Ha Hvar.
  pose proof (eana_var_payload_bound M classic HM i code Hvar) as Hic.
  assert (Hicap : er_order M i cap) by (exact (ean_order_transitive M classic HM i code cap Hic Hcode)).
  assert (His : ~er_order M slots i).
  { intro H. exact (Hslots (ean_order_transitive M classic HM slots i cap H Hicap)). }
  rewrite (ecs_term_table_exact cap D slots stride values c w n B z length code assignment value
    Hz Hhead Htrace Htable Hslots Hcode HA Ha (eas_h_var_typed M classic HM i code Hvar)).
  split.
  - intros [_ [Hvarrow|Hvhrow]].
    + destruct Hvarrow as (j & Hj & Hjs & Hjvar & Hfield).
      exact (enc_field_index M classic HM assignment D j i value
        (eas_h_var_injective_values M classic HM j i code Hjvar Hvar) Hfield).
    + destruct Hvhrow as (child & Hchild & x & Hx & Hless & Hsmall & [Hvh Htyped] & Hvalue & Hgraph).
      exfalso. exact (ecs_var_vh_disjoint M classic HM i child code Hvar Hvh).
  - intro Hvalue. split.
    + exact (ecs_assignment_value_bound M classic HM assignment D slots i value HA His Hvalue).
    + left. exists i. auto.
Qed.

Theorem ecs_term_table_vh cap D slots stride values c w n B z length code child assignment value :
  er_zero M z -> ean_field M c w z D -> ent_tower_trace M c w n B ->
  ecs_term_table M cap D slots stride c w n B length values ->
  ~er_order M slots cap -> er_order M code cap -> ecs_assignment M assignment D slots ->
  ~er_order M stride assignment -> eas_h_typed M true child -> eas_unary_graph M eap_vh_pattern child code ->
  (ecs_value M values D stride code assignment value <-> exists x,
    ~er_order M D x /\ ecs_value M values D stride child assignment x /\ eav_graph M c w n B x value).
Proof.
  intros Hz Hhead Htrace Htable Hslots Hcode HA Ha Hchild Hvh.
  assert (Hless : ~er_order M code child).
  { apply (eas_unary_child_strict M classic HM (EAPFixed (Atom 2))
      (EAPFork (EAPFixed (Atom 0)) (EAPCode 0)) child code);
      [right; apply EAWCodeRight, EAWCodeHere|exact Hvh]. }
  pose proof (ecs_term_child_cap child code cap Hless Hcode) as Hchildcap.
  rewrite (ecs_term_table_exact cap D slots stride values c w n B z length code assignment value
    Hz Hhead Htrace Htable Hslots Hcode HA Ha (eas_h_vh_typed M classic HM child code Hchild Hvh)).
  split.
  - intros [_ [Hvarrow|Hvhrow]].
    + destruct Hvarrow as (i & Hi & His & Hvar & Hfield). exfalso.
      exact (ecs_var_vh_disjoint M classic HM i child code Hvar Hvh).
    + destruct Hvhrow as (a & Hacap & x & Hx & Hca & HxD & [Hga Hta] & Hax & Hgraph).
      exists x. split; [exact HxD|]. split; [|exact Hgraph].
      exact (proj1 (ecs_value_proper M classic HM values D stride a child assignment assignment x x
        (ecs_unary_graph_injective M classic HM [Atom 2;Atom 0] a child code Hga Hvh)
        (er_eq_refl M A assignment) (er_eq_refl M A x)) Hax).
  - intros [x [Hx [Hvalue Hgraph]]]. split.
    + exact (eav_graph_domain M classic HM c w n B z D x value Hz Hhead Htrace Hx Hgraph).
    + right. exists child. split; [exact Hchildcap|]. exists x.
      split; [exact (ecs_strict_weak M classic HM x D Hx)|]. auto.
Qed.

End Laws.

Print Assumptions ecs_term_row_unique.
Print Assumptions ecs_typed_term_row_exists.
Print Assumptions ecs_term_table_exact.
Print Assumptions ecs_term_table_var.
Print Assumptions ecs_term_table_vh.
