(** The four direct propositional/quantifier-distribution schemas are true
    in the actual coded table, including for nonstandard formula holes. *)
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

From Hw Require Import EAProofNativeContextTruth.

Definition eac_prop_meaning M D stride truths fields kind assignment :=
  let P := fun a => ecs_truth M truths stride (fields 0%nat) a in
  let Q := fun a => ecs_truth M truths stride (fields 1%nat) a in
  let R := fun a => ecs_truth M truths stride (fields 2%nat) a in
  match kind with
  | EAP_K => P assignment -> Q assignment -> P assignment
  | EAP_S => (P assignment -> Q assignment -> R assignment) ->
      (P assignment -> Q assignment) -> P assignment -> R assignment
  | EAP_C => (~P assignment -> ~Q assignment) -> Q assignment -> P assignment
  | EAP_AllDist => eac_quantifier M D stride (fun a => P a -> Q a) assignment ->
      eac_quantifier M D stride P assignment -> eac_quantifier M D stride Q assignment
  end.

Section Patterns.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Variables cap D stride values truths length k : er_carrier M.
Variables fields numbers : nat -> er_carrier M.
Hypothesis Htable : ecs_truth_table M cap D stride values length truths.
Hypothesis Hcapacity : ecs_capacity M D k stride.
Hypothesis Hholes : forall i, eas_h_typed M false (fields i).

Theorem eac_prop_pattern_meaning kind :
  eac_truth_meaning M cap stride truths fields numbers (fun _ => false) (eap_prop_claim_pattern kind)
    (eac_prop_meaning M D stride truths fields kind).
Proof.
  destruct kind; cbn [eap_prop_claim_pattern eac_prop_meaning];
    repeat first [exact classic | exact HM | exact Htable | exact Hcapacity | exact Hholes |
      match goal with
      | |- eac_truth_meaning _ _ _ _ _ _ _ (eap_pat_imp _ _) _ => eapply eac_meaning_imp
      | |- eac_truth_meaning _ _ _ _ _ _ _ (eap_pat_not _) _ => eapply eac_meaning_not
      | |- eac_truth_meaning _ _ _ _ _ _ _ (eap_pat_all _) _ => eapply eac_meaning_all
      | |- eac_truth_meaning _ _ _ _ _ _ _ (EAPCode _) _ => eapply eac_meaning_hole
      | |- false = false => reflexivity
      end].
Qed.

Lemma eac_prop_meaning_valid kind assignment : eac_prop_meaning M D stride truths fields kind assignment.
Proof.
  destruct kind; cbn [eac_prop_meaning]; try tauto.
  - intros H Hq. apply classic. tauto.
  - intros Himp Hp x Hx b Hpush. exact (Himp x Hx b Hpush (Hp x Hx b Hpush)).
Qed.

Theorem eac_prop_pattern_sound kind code assignment : er_order M code cap -> ~er_order M stride assignment ->
  eas_pattern_values M (eap_prop_claim_pattern kind) fields numbers code -> ecs_truth M truths stride code assignment.
Proof.
  intros Hcode Ha Hpattern. apply (proj2 (proj2 (eac_prop_pattern_meaning kind) code Hcode Hpattern assignment Ha)).
  apply eac_prop_meaning_valid.
Qed.
End Patterns.

Theorem eac_prop_axiom_sound M (classic : forall P : Prop, ~~P -> P) (HM : er_model M)
    cap D stride values truths length k rho kind tag claim code assignment :
  ecs_truth_table M cap D stride values length truths -> ecs_capacity M D k stride ->
  er_term_denote M rho claim code -> er_order M code cap -> ~er_order M stride assignment ->
  er_formula_denote M rho (eap_prop_axiom_formula kind tag claim) -> ecs_truth M truths stride code assignment.
Proof.
  intros Htable Hcapacity Hcode Hbound Ha Hax. pose (A := er_model_algebra M HM).
  destruct (er_term_total M A rho tag) as [a Htag], (er_zero_total M A) as [z Hz].
  destruct (eac_context_native M classic HM _ _ _ (eap_prop_context kind) false rho tag claim a code z
    Htag Hcode Hz Hax) as [fields [Hfields [_ Hclaim]]].
  exact (eac_prop_pattern_sound M classic HM cap D stride values truths length k fields (fun _ => z)
    Htable Hcapacity Hfields kind code assignment Hbound Ha Hclaim).
Qed.

Print Assumptions eac_prop_pattern_sound.
Print Assumptions eac_prop_axiom_sound.
