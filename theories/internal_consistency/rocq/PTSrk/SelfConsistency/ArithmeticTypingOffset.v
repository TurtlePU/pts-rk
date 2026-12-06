From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticSuccessorDeductions ArithmeticArgumentPruning ArithmeticAuxiliaryTypingConstructors
 ArithmeticOffsetContextData ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetHeads
 ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffsetSyntax ArithmeticTypingOffsetInvariant ArithmeticTypingOffsetResults ArithmeticInductionSyntax ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTypingOffsetRuleResults ArithmeticTypingOffsetBranches ArithmeticPrefixRules ArithmeticMembershipInterpretation ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation ArithmeticFiniteRelationInduction ArithmeticFiniteTableInduction ArithmeticRememberedInvariant ArithmeticRememberedClosure ArithmeticHornClosureLaws ArithmeticRelativeInstanceSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticStandardOffsetSetup ArithmeticHeadOffsetSetup ArithmeticWeakOffsetSetup ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup.
Module ArithmeticTypingOffset.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier.ArithmeticTypingOffsetCarrier
 ArithmeticTypingOffsetHeads.ArithmeticTypingOffsetHeads ArithmeticTypingOffsetOperations.ArithmeticTypingOffsetOperations
 ArithmeticTypingOffsetTransport.ArithmeticTypingOffsetTransport ArithmeticTypingOffsetSyntax.ArithmeticTypingOffsetSyntax
 ArithmeticTypingOffsetInvariant.ArithmeticTypingOffsetInvariant.
Import ArithmeticTypingOffsetResults.ArithmeticTypingOffsetResults ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticTypingOffsetSyntax.ArithmeticTypingOffsetSyntax ArithmeticTypingOffsetInvariant.ArithmeticTypingOffsetInvariant.
Import ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticMembershipInterpretation.ArithmeticMembershipInterpretation
 ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
 ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation ArithmeticFiniteRelationInduction.ArithmeticFiniteRelationInduction
 ArithmeticFiniteTableInduction.ArithmeticFiniteTableInduction ArithmeticRememberedInvariant.ArithmeticRememberedInvariant
 ArithmeticHornClosureLaws.ArithmeticHornClosureLaws ArithmeticRelativeInstanceSyntax.ArithmeticRelativeInstanceSyntax.

Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticTypingOffsetSyntax.ArithmeticTypingOffsetSyntax
 ArithmeticTypingOffsetInvariant.ArithmeticTypingOffsetInvariant.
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
    + eapply (ArithmeticTypingOffsetBranches.all_branches _ (rename_parameters Datatypes.S P));[relax PM|relax PR|apply under,here].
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
  (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D k E)) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Add n (amount P);E]).
Proof.
  pose proof (property_of G P Wf [n;D] HM HF) as HP;rewrite property_inst in HP.
  exact (use_wf G P n D k E (wf_extract G P (src_aux P) n D (and_left _ _ _ HP) HF) HI).
Defined.
Definition typing_transport G P n D t A k E u B (HM:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;t;A]))
  (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HS:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;t;u]))
  (HT:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;A;B])) :
  derives G (result P (Add n (amount P)) E u B).
Proof.
  pose proof (property_of G P Typing [n;D;t;A] HM HF) as HP;rewrite property_inst in HP.
  exact (use_typing G P n D t A k E u B (typing_extract G P (src_aux P) n D t A (and_right _ _ _ HP) HF)
    (offset_context_capacity G P HM) HI HS HT).
Defined.

(** Both interfaces are literal closed EA deductions over all 48 setup fields. *)
Definition closed_parameters (z:nat) : parameters:=
 ArithmeticTypingOffsetParameters.TypingOffsetParameters (ArithmeticStandardOffsetSetup.StandardOffsetParameters (ArithmeticHeadOffsetSetup.HeadOffsetParameters (ArithmeticWeakOffsetSetup.WeakOffsetParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var (z+47)) (Var (z+46)) (Var (z+45)) (Var (z+44)) (Var (z+43))) (Var (z+42)) (Var (z+41)) (Var (z+40)) (Var (z+39)) (Var (z+38)) (Var (z+37)) (Var (z+36)) (Var (z+35)) (Var (z+34)) (Var (z+33)) (Var (z+32)) (Var (z+31)) (Var (z+30)) (Var (z+29)) (Var (z+28)) (Var (z+27)) (Var (z+26))) (Var (z+25)) (Var (z+24)) (Var (z+23))) (Var (z+22)) (Var (z+21)) (Var (z+20))) (Var (z+19)) (Var (z+18)) (Var (z+17)) (Var (z+16)) (Var (z+15)) (Var (z+14)) (Var (z+13)) (Var (z+12))) (Var (z+11)) (Var (z+10)) (Var (z+9)) (Var (z+8)) (Var (z+7)) (Var (z+6)) (Var (z+5)) (Var (z+4)) (Var (z+3)) (Var (z+2)) (Var (z+1)) (Var (z+0)).
Definition wf_universal : derives [] (ArithmeticQuantifierBlocks.alls 52
 (Imp (conditions (closed_parameters 4)) (
 Imp (fact (src_aux (closed_parameters 4)) (Succ (src_bound (closed_parameters 4))) (slot Wf) [(Var 3);(Var 2)]) (
 Imp (ArithmeticOffsetContextData.insertion (insert_table (closed_parameters 4)) (Succ (context_bound (closed_parameters 4))) (Var 3) (Var 2) (Var 1) (Var 0)) (
 fact (out_aux (closed_parameters 4)) (Succ (out_aux_bound (closed_parameters 4))) (slot Wf) [Add (Var 3) (amount (closed_parameters 4));(Var 0)]))))).
Proof. do 52 apply all_intro;do 3 apply imp_intro;
 eapply (wf_transport _ (closed_parameters 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under,under,here|apply under,here|apply here]. Defined.
Definition typing_universal : derives [] (ArithmeticQuantifierBlocks.alls 56
 (Imp (conditions (closed_parameters 8)) (
 Imp (fact (src_aux (closed_parameters 8)) (Succ (src_bound (closed_parameters 8))) (slot Typing) [(Var 7);(Var 6);(Var 5);(Var 4)]) (
 Imp (ArithmeticOffsetContextData.insertion (insert_table (closed_parameters 8)) (Succ (context_bound (closed_parameters 8))) (Var 7) (Var 6) (Var 3) (Var 2)) (
 Imp (fact (offset_table (closed_parameters 8)) (Succ (offset_bound (closed_parameters 8))) Shift [(Var 3);amount (closed_parameters 8);(Var 5);(Var 1)]) (
 Imp (fact (offset_table (closed_parameters 8)) (Succ (offset_bound (closed_parameters 8))) Shift [(Var 3);amount (closed_parameters 8);(Var 4);(Var 0)]) (
 result (closed_parameters 8) (Add (Var 7) (amount (closed_parameters 8))) (Var 2) (Var 1) (Var 0)))))))).
Proof. do 56 apply all_intro;do 5 apply imp_intro;
 eapply (typing_transport _ (closed_parameters 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
End ArithmeticTypingOffset.
Print Assumptions ArithmeticTypingOffset.candidate_closed.
Print Assumptions ArithmeticTypingOffset.table_preservation.
Print Assumptions ArithmeticTypingOffset.all_properties.
Print Assumptions ArithmeticTypingOffset.wf_transport.
Print Assumptions ArithmeticTypingOffset.typing_transport.
Print Assumptions ArithmeticTypingOffset.wf_universal.
Print Assumptions ArithmeticTypingOffset.typing_universal.
