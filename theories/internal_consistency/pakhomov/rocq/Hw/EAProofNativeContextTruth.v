(** Compositional truth for finite typed H contexts over native holes. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeOrder EAProofSyntaxPatterns EAProofSyntaxHConstructors
  EAProofPredicateDirectAxioms EAProofNativePatterns EAProofNativeSyntaxPatterns
  EAProofNativeSyntaxTyping EAProofNativeContextPatterns EAProofNativeDirectAxiomTyping
  EACodedSatisfactionAccess EACodedSatisfactionConstructorValues EACodedSatisfactionTables
  EACodedSatisfactionTruthLaws EACodedSatisfactionTruncationSemantics
  EACodedSatisfactionTruncationLaws EACodedSatisfactionQuantifierLaws.
Import ListNotations.
Unset Implicit Arguments.

Definition eac_truth_meaning M cap stride truths fields numbers (sort : nat -> bool) p (P : er_carrier M -> Prop) :=
  eac_h_pattern sort false p /\ forall code,
    er_order M code cap -> eas_pattern_values M p fields numbers code ->
    forall assignment, ~er_order M stride assignment ->
      (ecs_truth M truths stride code assignment <-> P assignment).
Definition eac_quantifier M D stride (P : er_carrier M -> Prop) assignment :=
  forall x, ~er_order M D x -> forall b, ecs_truncated_push M assignment D stride x b -> P b.
Section Contexts.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Variables cap D stride values truths length k : er_carrier M.
Variables fields numbers : nat -> er_carrier M.
Variable sort : nat -> bool.
Hypothesis Htable : ecs_truth_table M cap D stride values length truths.
Hypothesis Hcapacity : ecs_capacity M D k stride.
Hypothesis Hholes : forall i, eas_h_typed M (sort i) (fields i).

Lemma eac_meaning_hole i : sort i = false -> eac_truth_meaning M cap stride truths fields numbers sort (EAPCode i)
  (fun a => ecs_truth M truths stride (fields i) a).
Proof.
  intro Hsort. split; [rewrite <- Hsort; exact (EAC_Hole sort i)|]. intros code Hcode E assignment Ha.
  exact (ecs_truth_proper M classic HM truths stride code (fields i) assignment assignment E
    (er_eq_refl M A assignment)).
Qed.

Lemma eac_imp_child_bounds a b code : er_order M code cap -> eas_binary_graph M eap_imp_pattern a b code ->
  er_order M a cap /\ er_order M b cap.
Proof.
  intros Hcode Hg. split; apply (ecs_child_cap M classic HM _ code cap); try exact Hcode.
  - exact (eas_binary_child_strict M classic HM 0 (EAPFixed (Atom 4)) (EAPFork (EAPCode 0) (EAPCode 1))
      a b code (or_intror (EAWCodeLeft 0 _ _ (EAWCodeHere 0))) Hg).
  - exact (eas_binary_child_strict M classic HM 1 (EAPFixed (Atom 4)) (EAPFork (EAPCode 0) (EAPCode 1))
      a b code (or_intror (EAWCodeRight 1 _ _ (EAWCodeHere 1))) Hg).
Qed.

Lemma eac_meaning_imp p q P Q : eac_truth_meaning M cap stride truths fields numbers sort p P ->
  eac_truth_meaning M cap stride truths fields numbers sort q Q ->
  eac_truth_meaning M cap stride truths fields numbers sort (eap_pat_imp p q) (fun a => P a -> Q a).
Proof.
  intros [Hp HsemP] [Hq HsemQ]. split; [now apply EAC_Imp|]. intros code Hcode H assignment Ha.
  destruct (eac_binary_parts M classic HM [Atom 4] p q fields numbers code H) as [a [b [Hg [Hpa Hqb]]]].
  destruct (eac_imp_child_bounds a b code Hcode Hg) as [Hacap Hbcap].
  rewrite (ecs_truth_table_imp M classic HM cap D stride values truths length a b code assignment
    Htable Hcode Ha (eac_pattern_typed M classic HM sort false p Hp fields numbers a Hholes Hpa)
    (eac_pattern_typed M classic HM sort false q Hq fields numbers b Hholes Hqb) Hg),
    (HsemP a Hacap Hpa assignment Ha), (HsemQ b Hbcap Hqb assignment Ha). reflexivity.
Qed.

Lemma eac_meaning_not p P : eac_truth_meaning M cap stride truths fields numbers sort p P ->
  eac_truth_meaning M cap stride truths fields numbers sort (eap_pat_not p) (fun a => ~P a).
Proof.
  intros [Hp Hsem]. split; [now apply EAC_Not|]. intros code Hcode H assignment Ha.
  destruct (eac_unary_parts M classic HM [Atom 5] p fields numbers code H) as [a [Hg Hpa]].
  assert (Hacap : er_order M a cap).
  { apply (ecs_child_cap M classic HM a code cap); [|exact Hcode].
    exact (eas_unary_child_strict M classic HM (EAPFixed (Atom 5)) (EAPCode 0) a code
      (or_intror (EAWCodeHere 0)) Hg). }
  rewrite (ecs_truth_table_not M classic HM cap D stride values truths length a code assignment Htable Hcode Ha
    (eac_pattern_typed M classic HM sort false p Hp fields numbers a Hholes Hpa) Hg),
    (Hsem a Hacap Hpa assignment Ha). reflexivity.
Qed.

Lemma eac_meaning_all p P : eac_truth_meaning M cap stride truths fields numbers sort p P ->
  eac_truth_meaning M cap stride truths fields numbers sort (eap_pat_all p) (eac_quantifier M D stride P).
Proof.
  intros [Hp Hsem]. split; [now apply EAC_All|]. intros code Hcode H assignment Ha.
  destruct (eac_unary_parts M classic HM [Atom 6] p fields numbers code H) as [a [Hg Hpa]].
  assert (Hacap : er_order M a cap).
  { apply (ecs_child_cap M classic HM a code cap); [|exact Hcode].
    exact (eas_unary_child_strict M classic HM (EAPFixed (Atom 6)) (EAPCode 0) a code
      (or_intror (EAWCodeHere 0)) Hg). }
  rewrite (ecs_truth_table_all M classic HM cap D stride values truths length k a code assignment Htable Hcode Ha
    Hcapacity (eac_pattern_typed M classic HM sort false p Hp fields numbers a Hholes Hpa) Hg).
  split; intros Hvalid x Hx b Hpush.
  - apply (proj1 (Hsem a Hacap Hpa b (ecs_truncated_push_bound M classic HM assignment D stride x b k Hcapacity Hx Hpush))).
    exact (Hvalid x Hx b Hpush).
  - apply (proj2 (Hsem a Hacap Hpa b (ecs_truncated_push_bound M classic HM assignment D stride x b k Hcapacity Hx Hpush))).
    exact (Hvalid x Hx b Hpush).
Qed.

End Contexts.

Print Assumptions eac_meaning_imp.
Print Assumptions eac_meaning_all.
