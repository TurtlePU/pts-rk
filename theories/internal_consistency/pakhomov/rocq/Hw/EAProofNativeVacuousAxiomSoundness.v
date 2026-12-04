(** Uniform coded validity of the literal vacuous-quantifier axiom.  Its
    actual native renaming diagram transports truth through every bounded
    assignment update; no semantic schema or decoded formula is assumed. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeFieldSemantics EANativeTowerSemantics EAProofSyntaxPatterns
  EAProofPredicateDirectAxioms EAProofPredicateQuantifierAxioms
  EAProofNativePatterns EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping
  EAProofNativeContextPatterns EAProofNativeContextValues EAProofNativeContextTruth
  EAProofNativeVacuousAxiomBindings EAProofNativeRenamingTruth
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionTerms
  EACodedSatisfactionTables EACodedSatisfactionValidity EACodedSatisfactionTruncationSemantics.
Unset Implicit Arguments.

Section Soundness.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Variables cap D slots stride values truths c w n B z vlength tlength k : er_carrier M.
Hypothesis Hz : er_zero M z.
Hypothesis Hhead : ean_field M c w z D.
Hypothesis Htrace : ent_tower_trace M c w n B.
Hypothesis Hvalues : ecs_term_table M cap D slots stride c w n B vlength values.
Hypothesis Htruths : ecs_truth_table M cap D stride values tlength truths.
Hypothesis Hslots : ~er_order M slots cap.
Hypothesis Hsuccessor : er_successor M k slots.
Hypothesis Hcapacity : ecs_capacity M D k stride.

Lemma eac_vacuous_pattern_meaning pv pr numbers : eas_h_typed M false pv -> eas_h_typed M false pr ->
  eac_truth_meaning M cap stride truths (eapq_two pv pr) numbers (fun _ => false)
    eap_vacuous_claim_pattern
    (fun a => ecs_truth M truths stride pv a -> eac_quantifier M D stride
      (fun b => ecs_truth M truths stride pr b) a).
Proof.
  intros Hp Hr. assert (Hholes : forall i, eas_h_typed M false (eapq_two pv pr i)).
  { intros [|i]; assumption. }
  unfold eap_vacuous_claim_pattern.
  repeat first [exact classic | exact HM | exact Htruths | exact Hcapacity | exact Hholes |
    match goal with
    | |- eac_truth_meaning _ _ _ _ _ _ _ (eap_pat_imp _ _) _ => eapply eac_meaning_imp
    | |- eac_truth_meaning _ _ _ _ _ _ _ (eap_pat_all _) _ => eapply eac_meaning_all
    | |- eac_truth_meaning _ _ _ _ _ _ _ (EAPCode _) _ => eapply eac_meaning_hole
    | |- false = false => reflexivity
    end].
Qed.

Theorem eac_vacuous_axiom_valid rho tag claim code :
  er_term_denote M rho claim code -> er_order M code cap ->
  er_formula_denote M rho (eap_vacuous_axiom_formula tag claim) ->
  ecs_validity M cap D slots stride truths code.
Proof.
  intros Hcode Hcodecap Hax. destruct (er_term_total M A rho tag) as [a Ha].
  destruct (eac_vacuous_native M classic HM rho tag claim a code z Ha Hcode Hz Hax)
    as (pv & pr & Hp & Hr & Hren & Htag & Hpattern).
  pose proof (eac_vacuous_pattern_meaning pv pr (fun _ => z) Hp Hr) as Hmeaning.
  assert (Hholes : forall i, eas_h_typed M false (eapq_two pv pr i)).
  { intros [|i]; assumption. }
  assert (Hpcap : er_order M pv cap).
  { apply (ean_order_transitive M classic HM pv code cap); [|exact Hcodecap].
    exact (eac_pattern_hole_bound M classic HM 0 eap_vacuous_claim_pattern
      ltac:(unfold eap_vacuous_claim_pattern, eap_pat_imp, eap_pat_all, eap_pat_tag;
        eauto 8 using EAWCodeHere, EAWCodeLeft, EAWCodeRight)
      (eapq_two pv pr) (fun _ => z) code Hpattern). }
  assert (Hrcap : er_order M pr cap).
  { apply (ean_order_transitive M classic HM pr code cap); [|exact Hcodecap].
    exact (eac_pattern_hole_bound M classic HM 1 eap_vacuous_claim_pattern
      ltac:(unfold eap_vacuous_claim_pattern, eap_pat_imp, eap_pat_all, eap_pat_tag;
        eauto 8 using EAWCodeHere, EAWCodeLeft, EAWCodeRight)
      (eapq_two pv pr) (fun _ => z) code Hpattern). }
  split; [exact Hcodecap|]. split.
  - exact (eac_pattern_typed M classic HM (fun _ => false) false eap_vacuous_claim_pattern
      (proj1 Hmeaning) (eapq_two pv pr) (fun _ => z) code Hholes Hpattern).
  - intros assignment Hassignment HA.
    apply (proj2 (proj2 Hmeaning code Hcodecap Hpattern assignment Hassignment)).
    intros Htruth value Hvalue updated Hpush.
    exact (proj1 (eant_rename_zero_truth M classic HM cap D slots stride values truths c w n B z
      vlength tlength k Hz Hhead Htrace Hvalues Htruths Hslots Hsuccessor Hcapacity
      z pv pr assignment value updated Hren Hpcap Hrcap HA Hassignment Hvalue Hpush) Htruth).
Qed.

End Soundness.
Print Assumptions eac_vacuous_pattern_meaning.
Print Assumptions eac_vacuous_axiom_valid.
