(** The literal instantiation context. No language guard is added to the
    replacement; its completed-table value is sufficient when unused. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeFieldSemantics EANativeTowerSemantics EAProofSyntaxPatterns
  EAProofSyntaxTransformSubstitution EAProofPredicateDirectAxioms EAProofPredicateQuantifierAxioms
  EAProofNativePatterns EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping
  EAProofNativeContextPatterns EAProofNativeContextValues EAProofNativeContextTruth
  EAProofNativeInstantiateAxiomBindings EAProofNativeTransformFormulaGraph EAProofNativeSubstitutionTruth
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionTerms
  EACodedSatisfactionTables EACodedSatisfactionValidity EACodedSatisfactionTruncationSemantics
  EACodedSatisfactionTruncation.
Unset Implicit Arguments.

Definition eac_instantiate_context := eap_pat_imp (eap_pat_all (EAPCode 0)) (EAPCode 1).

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

Lemma eac_instantiate_rebind pv tv ps numbers code :
  eas_pattern_values M eap_instantiate_claim_pattern (eapq_three pv tv ps) numbers code <->
  eas_pattern_values M eac_instantiate_context (eapq_two pv ps) numbers code.
Proof. reflexivity. Qed.

Lemma eac_instantiate_pattern_meaning pv ps numbers : eas_h_typed M false pv -> eas_h_typed M false ps ->
  eac_truth_meaning M cap stride truths (eapq_two pv ps) numbers (fun _ => false) eac_instantiate_context
    (fun a => eac_quantifier M D stride (fun b => ecs_truth M truths stride pv b) a ->
      ecs_truth M truths stride ps a).
Proof.
  intros Hp Hs. assert (Hholes : forall i, eas_h_typed M false (eapq_two pv ps i)).
  { intros [|i]; assumption. }
  unfold eac_instantiate_context.
  repeat first [exact classic | exact HM | exact Htruths | exact Hcapacity | exact Hholes |
    match goal with
    | |- eac_truth_meaning _ _ _ _ _ _ _ (eap_pat_imp _ _) _ => eapply eac_meaning_imp
    | |- eac_truth_meaning _ _ _ _ _ _ _ (eap_pat_all _) _ => eapply eac_meaning_all
    | |- eac_truth_meaning _ _ _ _ _ _ _ (EAPCode _) _ => eapply eac_meaning_hole
    | |- false = false => reflexivity
    end].
Qed.

Theorem eac_instantiate_axiom_valid_from_substitution
    (Hsubstitution : forall replacement source target base value updated,
      er_order M replacement cap -> ecs_assignment M base D slots -> ~er_order M stride base ->
      eant_formula_transform M eapt_subst_variable replacement z source target ->
      eas_h_typed M false target -> er_order M source cap -> er_order M target cap ->
      ~er_order M D value -> ecs_value M values D stride replacement base value ->
      ecs_truncated_push M base D stride value updated ->
      (ecs_truth M truths stride source updated <-> ecs_truth M truths stride target base))
    rho tag claim tagvalue code :
  er_term_denote M rho tag tagvalue -> er_term_denote M rho claim code ->
  er_order M tagvalue cap -> er_order M code cap ->
  er_formula_denote M rho (eap_instantiate_axiom_formula tag claim) ->
  ecs_validity M cap D slots stride truths code.
Proof.
  intros Htag Hcode Htagcap Hcodecap Hax.
  destruct (eac_instantiate_native M classic HM rho tag claim tagvalue code z Htag Hcode Hz Hax)
    as (pv & tv & ps & Hp & Hs & Hsubst & Htaggraph & Hclaim).
  pose proof (proj1 (eac_instantiate_rebind pv tv ps (fun _ => z) code) Hclaim) as Hpattern.
  pose proof (eac_instantiate_pattern_meaning pv ps (fun _ => z) Hp Hs) as Hmeaning.
  assert (Hholes : forall i, eas_h_typed M false (eapq_two pv ps i)) by (intros [|i]; assumption).
  assert (Hpcap : er_order M pv cap).
  { exact (ean_order_transitive M classic HM pv code cap
      (eac_pattern_hole_bound M classic HM 0 eac_instantiate_context
        ltac:(unfold eac_instantiate_context; eauto 8 using EAWCodeHere, EAWCodeLeft, EAWCodeRight)
        (eapq_two pv ps) (fun _ => z) code Hpattern) Hcodecap). }
  assert (Hscap : er_order M ps cap).
  { exact (ean_order_transitive M classic HM ps code cap
      (eac_pattern_hole_bound M classic HM 1 eac_instantiate_context
        ltac:(unfold eac_instantiate_context; eauto 8 using EAWCodeHere, EAWCodeLeft, EAWCodeRight)
        (eapq_two pv ps) (fun _ => z) code Hpattern) Hcodecap). }
  assert (Htcap : er_order M tv cap).
  { exact (ean_order_transitive M classic HM tv tagvalue cap
      (eac_pattern_hole_bound M classic HM 1 eap_instantiate_tag_pattern
        ltac:(unfold eap_instantiate_tag_pattern; eauto 8 using EAWCodeHere, EAWCodeLeft, EAWCodeRight)
        (eapq_three pv tv ps) (fun _ => z) tagvalue Htaggraph) Htagcap). }
  split; [exact Hcodecap|]. split.
  - exact (eac_pattern_typed M classic HM (fun _ => false) false eac_instantiate_context
      (proj1 Hmeaning) (eapq_two pv ps) (fun _ => z) code Hholes Hpattern).
  - intros assignment Ha HA.
    apply (proj2 (proj2 Hmeaning code Hcodecap Hpattern assignment Ha)). intro Hall.
    destruct (ecs_term_table_values M classic HM cap D slots stride c w n B vlength values tv assignment Hvalues Htcap Ha)
      as [value [Hv [Hvalue _]]].
    destruct (ecs_truncated_push_total M classic HM assignment D stride value k Hcapacity Hv) as [updated [_ Hpush]].
    exact (proj1 (Hsubstitution tv pv ps assignment value updated Htcap HA Ha Hsubst Hs Hpcap Hscap Hv Hvalue Hpush)
      (Hall value Hv updated Hpush)).
Qed.

Theorem eac_instantiate_axiom_valid rho tag claim tagvalue code :
  er_term_denote M rho tag tagvalue -> er_term_denote M rho claim code ->
  er_order M tagvalue cap -> er_order M code cap ->
  er_formula_denote M rho (eap_instantiate_axiom_formula tag claim) ->
  ecs_validity M cap D slots stride truths code.
Proof.
  exact (eac_instantiate_axiom_valid_from_substitution
    (eant_substitution_zero_truth M classic HM cap D slots stride values truths c w n B z vlength tlength k
      Hz Hhead Htrace Hvalues Htruths Hslots Hsuccessor Hcapacity)
    rho tag claim tagvalue code).
Qed.

End Soundness.
Print Assumptions eac_instantiate_pattern_meaning.
Print Assumptions eac_instantiate_axiom_valid_from_substitution.
Print Assumptions eac_instantiate_axiom_valid.
