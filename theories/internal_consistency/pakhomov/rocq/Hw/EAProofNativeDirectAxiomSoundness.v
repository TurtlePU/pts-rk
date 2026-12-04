(** The complete direct axiom graph is valid in the concrete coded model.
    These eight families require no transformation or numeral hypotheses. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeFieldSemantics EANativeTowerSemantics EAProofPredicateDirectAxioms
  EAProofNativeDirectAxiomTyping EAProofNativePropositionalSoundness
  EAProofNativeEqualitySoundness EACodedSatisfactionAccess
  EACodedSatisfactionTerms EACodedSatisfactionTables
  EACodedSatisfactionTruncationSemantics EACodedSatisfactionValidity.
Unset Implicit Arguments.

Section Direct.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Variables cap D slots stride values truths c w n B z vlength tlength k : er_carrier M.
Hypothesis Hz : er_zero M z.
Hypothesis Hhead : ean_field M c w z D.
Hypothesis Htrace : ent_tower_trace M c w n B.
Hypothesis Hvalues : ecs_term_table M cap D slots stride c w n B vlength values.
Hypothesis Htruths : ecs_truth_table M cap D stride values tlength truths.
Hypothesis Hcapacity : ecs_capacity M D k stride.

Theorem eac_direct_axiom_sound rho tag claim code assignment :
  er_term_denote M rho claim code -> er_order M code cap -> ~er_order M stride assignment ->
  er_formula_denote M rho (eap_direct_axiom_formula tag claim) ->
  ecs_truth M truths stride code assignment.
Proof.
  intros Hcode Hbound Ha Hax. unfold eap_direct_axiom_formula in Hax.
  rewrite !(er_or_denote M classic) in Hax.
  destruct Hax as [Hax|[Hax|[Hax|[Hax|[Hax|[Hax|[Hax|Hax]]]]]]];
    first [eapply eac_prop_axiom_sound; eassumption | eapply eac_term_axiom_sound; eassumption].
Qed.

Theorem eac_direct_axiom_valid rho tag claim code :
  er_term_denote M rho claim code -> er_order M code cap ->
  er_formula_denote M rho (eap_direct_axiom_formula tag claim) ->
  ecs_validity M cap D slots stride truths code.
Proof.
  intros Hcode Hbound Hax. split; [exact Hbound|]. split.
  - exact (eac_direct_axiom_typed M classic HM rho tag claim code Hcode Hax).
  - intros assignment Ha _. exact (eac_direct_axiom_sound rho tag claim code assignment Hcode Hbound Ha Hax).
Qed.

End Direct.
Print Assumptions eac_direct_axiom_sound.
Print Assumptions eac_direct_axiom_valid.
