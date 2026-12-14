(** Full least-relation induction for joint Wf/Typing insertion. The
    finite candidate is constructed by bounded Separation; its closure is
    proved by every literal clause, not assumed from native correctness. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticContextInsertionSyntax
  ArithmeticInsertionBaseSyntax ArithmeticReadbackScopeBounds ArithmeticReadbackShiftSetup ArithmeticSubstitutionTransportCarrier
  ArithmeticLookupShiftSetup ArithmeticNormalCallBounds.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticFactTransport ArithmeticBinaryConstructors
  ArithmeticTypingShiftSetup ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier ArithmeticTypingShiftHeads
  ArithmeticTypingShiftOperations ArithmeticTypingShiftTransport ArithmeticTypingShiftSyntax ArithmeticTypingShiftInvariant
  ArithmeticAuxiliaryTypingConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticSuccessorDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticOperationLeaves ArithmeticShiftNodeView
  ArithmeticReadbackScopeSyntax ArithmeticTypingShiftWitnesses ArithmeticTypingShiftWitnessView ArithmeticTypingShiftResults.
From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticMembershipInterpretation
  ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation
  ArithmeticFiniteRelationInduction ArithmeticFiniteTableInduction ArithmeticRememberedInvariant ArithmeticRememberedClosure
  ArithmeticHornClosureLaws ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax
  ArithmeticTypingShiftBranches.
Module ArithmeticTypingShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import StructuralCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup ArithmeticTypingShiftModels.ArithmeticTypingShiftModels
  ArithmeticTypingShiftCarrier.ArithmeticTypingShiftCarrier ArithmeticTypingShiftHeads.ArithmeticTypingShiftHeads
  ArithmeticTypingShiftOperations.ArithmeticTypingShiftOperations ArithmeticTypingShiftTransport.ArithmeticTypingShiftTransport
  ArithmeticTypingShiftSyntax.ArithmeticTypingShiftSyntax ArithmeticTypingShiftInvariant.ArithmeticTypingShiftInvariant.
Import ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Import ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax
  ArithmeticTypingShiftWitnesses.ArithmeticTypingShiftWitnesses ArithmeticTypingShiftResults.ArithmeticTypingShiftResults.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticMembershipInterpretation.ArithmeticMembershipInterpretation ArithmeticPositiveSyntax.ArithmeticPositiveSyntax
  ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation
  ArithmeticFiniteRelationInduction.ArithmeticFiniteRelationInduction ArithmeticFiniteTableInduction.ArithmeticFiniteTableInduction
  ArithmeticRememberedInvariant.ArithmeticRememberedInvariant ArithmeticHornClosureLaws.ArithmeticHornClosureLaws
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax.ArithmeticRelativeInstanceSyntax.
Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticTypingShiftSyntax.ArithmeticTypingShiftSyntax
  ArithmeticTypingShiftInvariant.ArithmeticTypingShiftInvariant.
Definition relation P:=ArithmeticRelativeHornSyntax.operator program
  (shift_term (src_bound P)) (shift_term (src_original P)) (shift_term (Succ (src_bound P))).
Lemma relation_rename P f : ArithmeticPositiveSyntax.rename (lift_rename f) (relation P)=relation (rename_parameters f P).
Proof. unfold relation;rewrite ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Definition candidate_closed G P Q (HM:derives G (conditions P)) (HR:derives G (candidate P Q)) :
  derives G (ArithmeticPositiveClosureSyntax.closed (relation P) Q (Succ (src_bound P))).
Proof.
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
  pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite candidate_rename in PR.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply (ArithmeticRememberedClosure.install _ (relation (rename_parameters Datatypes.S P))
    (src_aux (rename_parameters Datatypes.S P)) (property (rename_parameters Datatypes.S P))
    (shift_term Q) (Succ (src_bound (rename_parameters Datatypes.S P))) (Var 0)).
  - apply least_closed;eapply source_auxiliary;relax PM.
  - relax PR.
  - apply under,here.
  - rewrite <-instance_formula.
    match goal with |-derives ?C _=>change (derives C (program_at program (shift_term (src_bound P)) (shift_term (src_original P))
      (Succ (shift_term (src_bound P))) (shift_term Q) (Succ (shift_term (src_bound P))) (Var 0))) end.
    rewrite program_self;apply here.
  - eapply ArithmeticRelativeHornCases.run.
    + eapply (ArithmeticTypingShiftBranches.all_branches _ (rename_parameters Datatypes.S P));[relax PM|relax PR|apply under,here].
    + rewrite program_self;apply here.
Defined.
Definition table_preservation G P (HM:derives G (conditions P)) :
  derives G (ArithmeticFiniteTableInduction.table_closed (relation P) (remember (src_aux P) (property P)) (Succ (src_bound P))).
Proof.
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
  apply all_intro,imp_intro,imp_intro.
  unfold ArithmeticPositiveActions.insert;rewrite relation_rename.
  eapply (candidate_closed _ (rename_parameters Datatypes.S P));[relax PM|].
  unfold candidate.
  match goal with |-derives ?C _=>change (derives C (ArithmeticFiniteSets.ArithmeticFiniteSets.realizes
    (remember (shift_term (src_aux P)) (property (rename_parameters Datatypes.S P))) (Var 0) (Succ (shift_term (src_bound P))))) end.
  rewrite <-(property_rename P Datatypes.S).
  unfold shift_term;rewrite <-(remember_rename (src_aux P) (property P) Datatypes.S).
  apply here.
Defined.
Definition all_properties G P (HM:derives G (conditions P)) :
  derives G (ArithmeticFiniteRelationInduction.invariant (remember (src_aux P) (property P)) (src_aux P) (Succ (src_bound P))).
Proof.
  eapply ArithmeticFiniteTableInduction.induction;[apply remember_bounded,property_bounded|exact (source_auxiliary G P HM)|exact (table_preservation G P HM)].
Defined.
Definition property_of G P op xs (HM:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot op) xs)) :
  derives G (inst (query op xs) (property P)).
Proof.
  pose proof (use_row G _ (Succ (src_bound P)) (query op xs) (all_properties G P HM) (and_left _ _ _ HF)) as H.
  change (derives G (Imp (inst (query op xs) (membership (src_aux P)))
    (inst (query op xs) (remember (src_aux P) (property P))))) in H.
  rewrite membership_inst,remember_inst in H.
  exact (and_right _ _ _ (imp_elim _ _ _ H (and_right _ _ _ HF))).
Defined.
Definition wf_transport G P n D k E (HM:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Wf) [n;D]))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E)) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Succ n;E]).
Proof.
  pose proof (property_of G P Wf [n;D] HM HF) as HP;rewrite property_inst in HP.
  exact (use_wf G P n D k E (wf_extract G P (src_aux P) n D (and_left _ _ _ HP) HF) HI).
Defined.
Definition typing_transport G P n D t A k E u B (HM:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;t;A]))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;u]))
  (HT:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;A;B])) :
  derives G (result P (Succ n) E u B).
Proof.
  pose proof (property_of G P Typing [n;D;t;A] HM HF) as HP;rewrite property_inst in HP.
  exact (use_typing G P n D t A k E u B (typing_extract G P (src_aux P) n D t A (and_right _ _ _ HP) HF)
    (shift_context_capacity G P HM) HI HS HT).
Defined.
End ArithmeticTypingShift.
Print Assumptions ArithmeticTypingShift.candidate_closed.
Print Assumptions ArithmeticTypingShift.table_preservation.
Print Assumptions ArithmeticTypingShift.all_properties.
Print Assumptions ArithmeticTypingShift.wf_transport.
Print Assumptions ArithmeticTypingShift.typing_transport.
