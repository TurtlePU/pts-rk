(** Completed-table selection agrees with every existing local row.  In
    particular V-bar needs no assignment-validity assumption: its child
    lookup is bounded even when the child's row used the explicit fallback. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeFieldSemantics EANativeFields EANativeRecoding EANativeTowerSemantics
  EAAckermannVBarSemantics EAAckermannVBarExistence
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofNativePatterns EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping
  EAProofNativeSyntaxViews EAProofNativeSyntaxDeterminacy EAProofNativeAtomsVariable
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionConstructorValues
  EACodedSatisfactionTermLocality EACodedSatisfactionTermRows EACodedSatisfactionTerms EACodedSatisfactionTermLaws.
Import ListNotations.
Unset Implicit Arguments.


Section Selection.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eac_value_row_iff cap D slots stride values c w n B length code assignment value :
  ecs_term_table M cap D slots stride c w n B length values -> er_order M code cap ->
  ~er_order M stride assignment ->
  (exists u, ecs_term_row M cap D slots stride values c w n B code assignment u) ->
  (ecs_value M values D stride code assignment value <->
   ecs_term_row M cap D slots stride values c w n B code assignment value).
Proof.
  intros Htable Hcode Ha [u Hu].
  assert (Hrow : forall v, ecs_value M values D stride code assignment v ->
    ecs_term_row M cap D slots stride values c w n B code assignment v).
  { intros v Hv. apply (proj1 (ecs_term_row_denote M classic HM cap D slots stride values c w n B code assignment v)).
    apply (ecs_term_table_row M cap D slots stride c w n B length values code assignment v Htable Hcode Ha Hv).
    exists u. exact (proj2 (ecs_term_row_denote M classic HM cap D slots stride values c w n B code assignment u) Hu). }
  split; [apply Hrow|]. intro Hv.
  destruct (ecs_term_table_values M classic HM cap D slots stride c w n B length values code assignment
    Htable Hcode Ha) as [x [Hx [Hvalue Hcompleted]]].
  exact (proj1 (ecs_value_proper M classic HM values D stride code code assignment assignment x value
    (er_eq_refl M A code) (er_eq_refl M A assignment)
    (ecs_term_row_unique M classic HM cap D slots stride values c w n B code assignment x value (Hrow x Hvalue) Hv)) Hvalue).
Qed.

Theorem eac_value_vh cap D slots stride values c w n B z length code child assignment value :
  er_zero M z -> ean_field M c w z D -> ent_tower_trace M c w n B ->
  ecs_term_table M cap D slots stride c w n B length values ->
  er_order M code cap ->
  ~er_order M stride assignment -> eas_h_typed M true child -> eas_unary_graph M eap_vh_pattern child code ->
  (ecs_value M values D stride code assignment value <-> exists x,
    ~er_order M D x /\ ecs_value M values D stride child assignment x /\ eav_graph M c w n B x value).
Proof.
  intros Hz Hhead Htrace Htable Hcode Ha Hchild Hvh.
  assert (Hless : ~er_order M code child).
  { apply (eas_unary_child_strict M classic HM (EAPFixed (Atom 2))
      (EAPFork (EAPFixed (Atom 0)) (EAPCode 0)) child code);
      [right; apply EAWCodeRight, EAWCodeHere|exact Hvh]. }
  pose proof (ecs_term_child_cap M classic HM child code cap Hless Hcode) as Hchildcap.
  assert (Hex : exists u, ecs_term_row M cap D slots stride values c w n B code assignment u).
  { destruct (ecs_term_table_values M classic HM cap D slots stride c w n B length values child assignment
      Htable Hchildcap Ha) as [x [Hx [Hvalue Hcompleted]]].
    destruct (eav_graph_total M classic HM c w n B z D x Hz Hhead Htrace Hx) as [u [Hu Hgraph]].
    exists u. split; [exact Hu|]. right. exists child. split; [exact Hchildcap|].
    exists x. split; [exact (ecs_strict_weak M classic HM x D Hx)|]. auto. }
  rewrite (eac_value_row_iff cap D slots stride values c w n B length code assignment value Htable Hcode Ha Hex).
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

End Selection.
Print Assumptions eac_value_row_iff.
Print Assumptions eac_value_vh.
