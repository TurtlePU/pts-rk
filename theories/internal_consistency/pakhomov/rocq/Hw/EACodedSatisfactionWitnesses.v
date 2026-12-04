(** Concrete table witnesses and the final chronological-soundness adapter.
    The only remaining premise of the adapter is validity of the actual
    complete axiom graph; no semantic record is postulated. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EAProofPredicateAxioms HConsistencyNativeSoundness
  EACodedSatisfactionTerms EACodedSatisfactionTables EACodedSatisfactionValidity
  EACodedSatisfactionValidityRules EACodedSatisfactionTruncationSemantics EACodedSatisfactionContradiction.
Unset Implicit Arguments.

Section Witnesses.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

(** slots=cap+1, stride=2^(D*slots), length=slots*stride.  Both quantifier
    updates and all code/assignment table addresses use these same bounds. *)
Theorem ecs_model_tables_exist cap D c w n B z : er_zero M z -> ~er_order M D z ->
  exists slots stride length values truths,
    er_successor M cap slots /\ ecs_capacity M D cap stride /\ er_multiplication M slots stride length /\
    ecs_term_table M cap D slots stride c w n B length values /\
    ecs_truth_table M cap D stride values length truths.
Proof.
  intros Hz HD. destruct (er_unary_total M A 0 cap) as [slots Hslots],
    (er_binary_total M A 1 D slots) as [span Hspan], (er_unary_total M A 1 span) as [stride Hstride],
    (er_binary_total M A 1 slots stride) as [length Hlength].
  destruct (ecs_term_table_exists M classic HM cap D slots stride c w n B z slots length Hz HD Hslots Hlength)
    as [values Hvalues].
  destruct (ecs_truth_table_exists M classic HM cap D stride values slots length Hslots Hlength) as [truths Htruths].
  exists slots,stride,length,values,truths. split; [exact Hslots|].
  split; [exists slots,span; auto|]. auto.
Qed.

Theorem ecs_finite_truth_from_axioms cap D slots stride values truths c w n B vlength tlength k z :
  ecs_term_table M cap D slots stride c w n B vlength values ->
  ecs_truth_table M cap D stride values tlength truths -> er_successor M k slots -> ecs_capacity M D k stride ->
  er_zero M z -> ~er_order M D z ->
  (forall rho ta tc a code, er_term_denote M rho ta a -> er_term_denote M rho tc code ->
    er_order M a cap -> er_order M code cap -> er_formula_denote M rho (eap_axiom_formula ta tc) ->
    ecs_validity M cap D slots stride truths code) -> hcn_finite_truth M cap.
Proof.
  intros HV HT Hslots Hcapacity Hz HD Haxiom.
  refine {| hcn_valid_claim := ecs_validity M cap D slots stride truths;
    hcn_valid_definable := ecs_validity_bounded_definable M classic HM cap D slots stride truths;
    hcn_valid_rules := ecs_validity_rule_laws M classic HM cap D slots stride values truths tlength k
      eap_axiom_formula HT Hslots Hcapacity Haxiom |}.
  intros rho code Hcode.
  exact (ecs_contradiction_false M classic HM cap D slots stride values truths c w n B vlength tlength k z rho code
    HV HT Hcapacity Hz HD Hcode).
Qed.

End Witnesses.

Print Assumptions ecs_model_tables_exist.
Print Assumptions ecs_finite_truth_from_axioms.
