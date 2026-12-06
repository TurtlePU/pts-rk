(** Small finite-context combinators used by set-theoretic axiom schemas.
    Their holes may mix term and formula codes; no hole is decoded. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeFieldSemantics EANativeFields EAProofSyntaxPatterns EAProofSyntaxHConstructors
  EAProofPredicateDirectAxioms EAProofPredicateNumeral EAProofNativePatterns
  EAProofNativeSyntaxPatterns EAProofNativeSyntaxShapes EAProofNativeSyntaxTyping
  EAProofNativeAtomsVariable EAProofNativeContextPatterns EAProofNativeContextTruth
  EAProofNativeContextTruthDerived EAProofNativeContextValues EAProofNativeValueSelection
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionConstructorValues
  EACodedSatisfactionTerms EACodedSatisfactionTermRows EACodedSatisfactionTables
  EACodedSatisfactionTruthLaws EACodedSatisfactionTruncationSemantics.
Import ListNotations.
Unset Implicit Arguments.

Definition ecs_existential M D stride (P : er_carrier M -> Prop) assignment :=
  exists x, ~er_order M D x /\ exists b,
    ecs_truncated_push M assignment D stride x b /\ P b.

Section Contexts.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Variables cap D slots stride values truths c w n B vlength tlength k : er_carrier M.
Variables fields numbers : nat -> er_carrier M.
Variable sort : nat -> bool.
Hypothesis Hvalues : ecs_term_table M cap D slots stride c w n B vlength values.
Hypothesis Htruths : ecs_truth_table M cap D stride values tlength truths.
Hypothesis Hcapacity : ecs_capacity M D k stride.
Hypothesis Hholes : forall i, eas_h_typed M (sort i) (fields i).

Theorem ecs_meaning_ex p P : eac_truth_meaning M cap stride truths fields numbers sort p P ->
  eac_truth_meaning M cap stride truths fields numbers sort (eap_pat_ex p)
    (ecs_existential M D stride P).
Proof.
  intro Hp. apply (eac_meaning_ext M cap stride truths fields numbers sort (eap_pat_ex p)
    (fun a => ~eac_quantifier M D stride (fun b => ~P b) a) (ecs_existential M D stride P)).
  - apply (eac_meaning_not M classic HM cap D stride values truths tlength fields numbers sort Htruths Hholes).
    apply (eac_meaning_all M classic HM cap D stride values truths tlength k fields numbers sort Htruths Hcapacity Hholes).
    exact (eac_meaning_not M classic HM cap D stride values truths tlength fields numbers sort Htruths Hholes p P Hp).
  - intro a. unfold eac_quantifier, ecs_existential. split.
    + intro H. apply classic. intro Hnone. apply H. intros x Hx b Hpush HP.
      apply Hnone. exists x. split; [exact Hx|]. exists b. auto.
    + intros [x [Hx [b [Hpush HP]]]] H. exact (H x Hx b Hpush HP).
Qed.

Theorem ecs_meaning_atomic_holes (membership : bool) i j : sort i = true -> sort j = true ->
  eac_truth_meaning M cap stride truths fields numbers sort
    (if membership then eap_pat_mem (EAPCode i) (EAPCode j) else eap_pat_eq (EAPCode i) (EAPCode j))
    (eac_atomic_value M membership D
      (fun a x => ecs_value M values D stride (fields i) a x)
      (fun a x => ecs_value M values D stride (fields j) a x)).
Proof.
  intros Hi Hj. split.
  - destruct membership; [apply EAC_Mem|apply EAC_Eq];
      [rewrite <- Hi|rewrite <- Hj|rewrite <- Hi|rewrite <- Hj]; apply EAC_Hole.
  - intros code Hcode Hpattern assignment Ha.
    pose (tags := if membership then [Atom 2;Atom 0] else [Atom 0]).
    assert (Hpat : eas_pattern_values M (eas_tagged_pattern tags (EAPFork (EAPCode i) (EAPCode j))) fields numbers code)
      by (destruct membership; exact Hpattern).
    destruct (eac_binary_parts M classic HM tags (EAPCode i) (EAPCode j) fields numbers code Hpat)
      as [a [b [Hg [Ea Eb]]]].
    assert (Hgraph : eas_binary_graph M (if membership then eap_mem_pattern else eap_eq_pattern) a b code)
      by (destruct membership; exact Hg).
    assert (Hta : eas_h_typed M true a).
    { apply (proj2 (eas_h_typed_proper M HM true a (fields i) Ea)). rewrite <- Hi. apply Hholes. }
    assert (Htb : eas_h_typed M true b).
    { apply (proj2 (eas_h_typed_proper M HM true b (fields j) Eb)). rewrite <- Hj. apply Hholes. }
    destruct (ecs_atomic_children M classic HM membership a b code Hgraph) as [Hca Hcb].
    destruct (ecs_term_table_values M classic HM cap D slots stride c w n B vlength values a assignment
      Hvalues (ecs_child_cap M classic HM a code cap Hca Hcode) Ha) as [u [Hu [Hau _]]],
      (ecs_term_table_values M classic HM cap D slots stride c w n B vlength values b assignment
      Hvalues (ecs_child_cap M classic HM b code cap Hcb Hcode) Ha) as [v [Hv [Hbv _]]].
    assert (Hiu : ecs_value M values D stride (fields i) assignment u).
    { exact (proj1 (ecs_value_proper M classic HM values D stride a (fields i) assignment assignment u u Ea
        (er_eq_refl M A assignment) (er_eq_refl M A u)) Hau). }
    assert (Hjv : ecs_value M values D stride (fields j) assignment v).
    { exact (proj1 (ecs_value_proper M classic HM values D stride b (fields j) assignment assignment v v Eb
        (er_eq_refl M A assignment) (er_eq_refl M A v)) Hbv). }
    rewrite (ecs_truth_table_atomic M classic HM membership cap D stride values truths tlength a b code assignment u v
      Htruths Hcode Ha Hta Htb Hgraph Hu Hv Hau Hbv).
    split.
    + intro Htest. exists u,v. repeat first [assumption | split].
    + intros [x [y [Hx [Hy [Hix [Hjy Htest]]]]]].
      exact (proj1 (ecs_atomic_value_proper M classic HM membership x u y v
        (ecs_value_unique M classic HM values D stride (fields i) assignment x u Hix Hiu)
        (ecs_value_unique M classic HM values D stride (fields j) assignment y v Hjy Hjv)) Htest).
Qed.

Theorem ecs_variable_value_from_field code assignment i value :
  er_order M code cap -> ~er_order M stride assignment -> eas_var_graph M i code ->
  ~er_order M slots i -> ~er_order M D value -> ean_field M assignment D i value ->
  ecs_value M values D stride code assignment value.
Proof.
  intros Hcode Ha Hg His Hv Hfield.
  assert (Hr : ecs_term_row M cap D slots stride values c w n B code assignment value).
  { split; [exact Hv|]. left. exists i. split.
    - exact (ean_order_transitive M classic HM i code cap (eana_var_payload_bound M classic HM i code Hg) Hcode).
    - auto. }
  apply (proj2 (eac_value_row_iff M classic HM cap D slots stride values c w n B vlength code assignment value
    Hvalues Hcode Ha ltac:(now exists value))). exact Hr.
Qed.

End Contexts.
Print Assumptions ecs_meaning_ex.
Print Assumptions ecs_meaning_atomic_holes.
Print Assumptions ecs_variable_value_from_field.
