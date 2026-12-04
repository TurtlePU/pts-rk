(** All seven branches of the unchanged THFinite axiom graph are valid in
    one concrete bounded model. No axiom-family validity premise remains. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeDivision EANativeFieldSemantics EANativeTowerSemantics EAAckermannModelCarrier
  EAProofPredicateAxioms EAProofNativeDirectAxiomSoundness EAProofNativeVacuousAxiomSoundness
  EAProofNativeInstantiateAxiomSoundness EAProofNativeBinaryHAxiomSoundness
  EAProofNativeNumeralAxiomSoundness EACodedSatisfactionSeparationAxiom
  EACodedSatisfactionTerms EACodedSatisfactionTables EACodedSatisfactionValidity
  EACodedSatisfactionTruncationSemantics.
Unset Implicit Arguments.

Section AxiomValidity.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Variables cap D slots stride values truths length c w n B : er_carrier M.
Variable z : eah_carrier M D.
Variable k : er_carrier M.
Hypothesis Hhalf : ean_half_relation M cap n.
Hypothesis Hz : er_zero M (eah_value M D z).
Hypothesis Hhead : ean_field M c w (eah_value M D z) D.
Hypothesis Htrace : ent_tower_trace M c w n B.
Hypothesis Hvalues : ecs_term_table M cap D slots stride c w n B length values.
Hypothesis Htruths : ecs_truth_table M cap D stride values length truths.
Hypothesis Hslots : ~er_order M slots cap.
Hypothesis Hsuccessor : er_successor M k slots.
Hypothesis Hcapacity : ecs_capacity M D k stride.

Theorem ecs_axiom_valid rho tag claim tagvalue code :
  er_term_denote M rho tag tagvalue -> er_term_denote M rho claim code ->
  er_order M tagvalue cap -> er_order M code cap ->
  er_formula_denote M rho (eap_axiom_formula tag claim) ->
  ecs_validity M cap D slots stride truths code.
Proof.
  intros Htag Hcode Htagcap Hcodecap Hax. unfold eap_axiom_formula in Hax.
  rewrite !(er_or_denote M classic) in Hax.
  destruct Hax as [Hax|[Hax|[Hax|[Hax|[Hax|[Hax|Hax]]]]]].
  - exact (eac_direct_axiom_valid M classic HM cap D slots stride values truths c w n B (eah_value M D z)
      length length k Hz Hhead Htrace Hvalues Htruths Hcapacity rho tag claim code Hcode Hcodecap Hax).
  - exact (eac_vacuous_axiom_valid M classic HM cap D slots stride values truths c w n B (eah_value M D z)
      length length k Hz Hhead Htrace Hvalues Htruths Hslots Hsuccessor Hcapacity
      rho tag claim code Hcode Hcodecap Hax).
  - exact (eac_instantiate_axiom_valid M classic HM cap D slots stride values truths c w n B (eah_value M D z)
      length length k Hz Hhead Htrace Hvalues Htruths Hslots Hsuccessor Hcapacity
      rho tag claim tagvalue code Htag Hcode Htagcap Hcodecap Hax).
  - exact (eac_binary_h_axiom_valid M classic HM cap D slots stride values truths c w n B (eah_value M D z)
      length length k Hz Hhead Htrace Hvalues Htruths Hslots Hsuccessor Hcapacity
      rho EAProofPredicateBinaryHAxioms.EAP_Ext tag claim code Hcode Hcodecap Hax).
  - exact (ecs_sep_axiom_valid M classic HM cap D slots stride values truths c w n B (eah_value M D z)
      length length k Hz Hhead Htrace Hvalues Htruths Hslots Hsuccessor Hcapacity
      rho tag claim tagvalue code Htag Hcode Htagcap Hcodecap Hax).
  - exact (eac_binary_h_axiom_valid M classic HM cap D slots stride values truths c w n B (eah_value M D z)
      length length k Hz Hhead Htrace Hvalues Htruths Hslots Hsuccessor Hcapacity
      rho EAProofPredicateBinaryHAxioms.EAP_Hierarchy tag claim code Hcode Hcodecap Hax).
  - exact (eann_hnum_axiom_valid M classic HM cap D slots stride values truths length c w n B z k
      Hhalf Hz Hhead Htrace Hvalues Htruths Hslots Hsuccessor Hcapacity
      rho tag claim tagvalue code Htag Hcode Htagcap Hcodecap Hax).
Qed.

End AxiomValidity.
Print Assumptions ecs_axiom_valid.
