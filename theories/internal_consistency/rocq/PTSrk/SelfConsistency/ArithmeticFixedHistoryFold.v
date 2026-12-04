(** Bounded induction folds every certified history without spending tower levels. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticTermNodesProgram ArithmeticStrongInduction ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardBudget ArithmeticFixedForwardModels ArithmeticNormalNodeEnvelope ArithmeticForwardState ArithmeticNormalHistorySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticAffineIterationEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoveryCapacity ArithmeticStandardBounds ArithmeticTermTowerBounds ArithmeticAffineIterationEnvelope ArithmeticAdditionOrder ArithmeticSuccessorDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticFixedHistoryBudget ArithmeticNormalizedFacts ArithmeticNormalStepProgram ArithmeticStandardChainSyntax ArithmeticStandardBoundedPrefix ArithmeticNormalHistorySyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticRawSubstitutionModelSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticFixedHistorySyntax ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity ArithmeticNormalizedProgram ArithmeticNormalHistoryTraversal ArithmeticConstructedNormalStepInput ArithmeticDomainDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticFixedHistoryModels ArithmeticConstructedNormalStep ArithmeticConstructedContractSyntax ArithmeticStandardExtensionBounds ArithmeticCountedModelBounds ArithmeticTermNodesCodeBound ArithmeticModelTelescope ArithmeticStandardExtensionBudget ArithmeticProductComparison ArithmeticForwardWorkEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticFixedHistoryStep ArithmeticFixedForwardInvariant ArithmeticFactTransport.
Module ArithmeticFixedHistoryFold.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds.

Import ArithmeticFixedHistoryBudget.ArithmeticFixedHistoryBudget ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Import ArithmeticFixedHistorySyntax.ArithmeticFixedHistorySyntax ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Import ArithmeticFixedHistoryModels.ArithmeticFixedHistoryModels ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Definition stopped G f i p j u (HC:derives G (conditions f))
 (HS:derives G (state f i p j u)) (HE:derives G (Eq i Zero)) : derives G (result f).
Proof.
 pose proof (ArithmeticNormalHistoryTraversal.finish G (f 4) (f 15) i u (f 14) HE (current_digit G f i p j u HS) (endpoint_digit G f HC)) as EU.
 apply and_intro.
 - eapply (ArithmeticFactTransport.transport G (f 7) (Succ (carrier f)) Scope [f 12;u] [f 12;f 14]);
   [exact (eq_reflexivity G (f 12),(EU,tt))|exact (current_scope G f i p j u HS)].
 - eapply ArithmeticStandardBoundedPrefix.introduce.
   + eapply transitive;[exact (work_bound G f i p j u HS)|apply ArithmeticAffineIterationEnvelope.monotone;exact (elapsed_bound G f i p j u HS)].
   + eapply (ArithmeticStandardBounds.transport G (carrier f) (f 10) (f 12) (f 13) j u (f 12) (f 13) j (f 14));
     [apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact EU|exact (current_standard G f i p j u HS)].
Defined.
Definition with_count G f i a p j u v d (HC:derives G (conditions f))
 (IH:derives G (before (property f) i)) (HS:derives G (state f i p j u))
 (HE:derives G (Eq i (Succ a)))
 (DV:derives G (digitF (f 15) (ArithmeticNormalHistorySyntax.width (f 4)) a v))
 (SC:derives G (fact (f 7) (Succ (carrier f)) Scope [f 12;v]))
 (BD:derives G (Le d (work f (Succ p))))
 (SD:derives G (ArithmeticStandardProgram.fact (carrier f) (f 10) (f 12) (f 13) d v)) : derives G (result f).
Proof.
 pose proof (ArithmeticFixedForwardInvariant.smaller G i a HE) as AI.
 assert (NS:derives G (state f a (Succ p) d v)).
 { unfold state;apply and_intro;[exact SC|apply and_intro;[exact SD|]].
   apply and_intro;[exact DV|apply and_intro].
   - exact (ArithmeticNormalHistoryTraversal.shorten G (f 4) (f 5) (f 12) (f 15) i a (forget_successor G a i AI) (current_rows G f i p j u HS)).
   - apply and_intro;[exact (ArithmeticFixedForwardInvariant.advance_clock G p i a (f 6) (clock_bound G f i p j u HS) HE)|exact BD]. }
 exact (prior G f i a (Succ p) d v IH AI (assignment_bounds G f a (Succ p) d v NS) NS).
Defined.
Definition with_next G f i a p j u v (HC:derives G (conditions f))
 (IH:derives G (before (property f) i)) (HS:derives G (state f i p j u))
 (HE:derives G (Eq i (Succ a)))
 (HN:derives G (ArithmeticNormalHistoryTraversal.next (f 4) (f 5) (f 12) (f 15) a u v)) : derives G (result f).
Proof.
 assert (PP:derives G (Le (Succ p) (f 6))).
 { eapply transitive;[apply extend_right|exact (ArithmeticFixedForwardInvariant.advance_clock G p i a (f 6) (clock_bound G f i p j u HS) HE)]. }
 pose proof (ArithmeticFixedHistoryStep.construct G f p j u v HC PP (work_bound G f i p j u HS) (current_scope G f i p j u HS) (current_standard G f i p j u HS) (and_right _ _ _ HN)) as NX.
 pose proof (and_left _ _ _ HN) as DV.
 pose proof (and_left _ _ _ NX) as SC.
 pose proof (and_right _ _ _ NX) as EX.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;rewrite conditions_rename in PHC;cbn [rename_formula rename_term map] in PHC.
 pose proof (renaming _ _ Datatypes.S IH) as PIH;rewrite before_rename,property_rename in PIH;cbn [rename_formula rename_term map] in PIH.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite state_rename in PHS;cbn [rename_formula rename_term map] in PHS.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;cbn [rename_formula rename_term map] in PHE.
 pose proof (renaming _ _ Datatypes.S DV) as PDV;rewrite bounded_digit_rename,ArithmeticNormalHistorySyntax.width_rename in PDV;cbn [rename_formula rename_term map] in PDV.
 pose proof (renaming _ _ Datatypes.S SC) as PSC;rewrite fact_rename in PSC;cbn [rename_formula rename_term map] in PSC;rewrite carrier_rename in PSC.
 unfold ArithmeticStandardBoundedPrefix.result in EX;eapply ex_elim;[exact EX|];unfold shift_formula;rewrite result_rename.
 eapply (with_count _ (fun z=>shift_term (f z)) (shift_term i) (shift_term a) (shift_term p) (shift_term j) (shift_term u) (shift_term v) (Var 0));
 [relax PHC|relax PIH|relax PHS|relax PHE|relax PDV|relax PSC| |].
 - match goal with |-derives ?C _=>change (derives C (Le (Var 0) (shift_term (work f (Succ p))))) end;eapply and_left;apply here.
 - unfold shift_term;rewrite <-carrier_rename;eapply and_right;apply here.
Defined.
Definition advance G f i a p j u (HC:derives G (conditions f))
 (IH:derives G (before (property f) i)) (HS:derives G (state f i p j u))
 (HE:derives G (Eq i (Succ a))) : derives G (result f).
Proof.
 pose proof (ArithmeticNormalHistoryTraversal.previous G (f 4) (f 5) (f 12) (f 15) i a u HE (current_digit G f i p j u HS) (current_rows G f i p j u HS)) as EX.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;rewrite conditions_rename in PHC;cbn [rename_formula rename_term] in PHC.
 pose proof (renaming _ _ Datatypes.S IH) as PIH;rewrite before_rename,property_rename in PIH;cbn [rename_formula rename_term] in PIH.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite state_rename in PHS;cbn [rename_formula rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;cbn [rename_formula rename_term] in PHE.
 unfold ArithmeticNormalHistoryTraversal.result in EX;eapply ex_elim;[exact EX|];unfold shift_formula;rewrite result_rename.
 eapply (with_next _ (fun z=>shift_term (f z)) (shift_term i) (shift_term a) (shift_term p) (shift_term j) (shift_term u) (Var 0));
 [relax PHC|relax PIH|relax PHS|relax PHE|eapply and_right;apply here].
Defined.
Definition positive G f i p j u (HC:derives G (conditions f))
 (IH:derives G (before (property f) i)) (HS:derives G (state f i p j u))
 (HP:derives G (BEx i (Eq (shift_term i) (Succ (Var 0))))) : derives G (result f).
Proof.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;rewrite conditions_rename in PHC.
 pose proof (renaming _ _ Datatypes.S IH) as PIH;rewrite before_rename,property_rename in PIH.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite state_rename in PHS.
 eapply ex_elim;[exact HP|];unfold shift_formula;rewrite result_rename.
 eapply (advance _ (fun z=>shift_term (f z)) (shift_term i) (Var 0) (shift_term p) (shift_term j) (shift_term u));
 [relax PHC|relax PIH|relax PHS|eapply and_right;apply here].
Defined.
Definition point_step G f i p j u (HC:derives G (conditions f))
 (IH:derives G (before (property f) i)) (HS:derives G (state f i p j u)) : derives G (result f).
Proof.
 eapply or_elim;[exact (ArithmeticNormalHistoryTraversal.split G i)| |].
 - eapply (stopped _ f i p j u);[relax HC|relax HS|apply here].
 - eapply (positive _ f i p j u);[relax HC|relax IH|relax HS|apply here].
Defined.
Definition at_step G f i (HC:derives G (conditions f)) (IH:derives G (before (property f) i)) : derives G (at_code f i).
Proof.
 pose proof (push 3 (domain f) G _ HC) as PC;unfold raise in PC;rewrite conditions_rename in PC.
 pose proof (push 3 (domain f) G _ IH) as PI;unfold raise in PI;rewrite before_rename,property_rename in PI.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro.
 eapply (point_step _ (fun z=>up 3 (f z)));[relax PC|relax PI|apply here].
Defined.
Definition all_paths G f (HC:derives G (conditions f)) : derives G (All (property f)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite conditions_rename in PC.
 apply all_intro,imp_intro;eapply (at_step _ (fun z=>shift_term (f z)));[relax PC|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property f)) end;apply here.
Defined.
Definition run G f i p j u (HC:derives G (conditions f)) (HS:derives G (state f i p j u)) : derives G (result f).
Proof. pose proof (all_elim G _ i (all_paths G f HC)) as HA;rewrite property_inst in HA.
 exact (use_at G f i p j u HA (assignment_bounds G f i p j u HS) HS). Defined.
Definition inputs (f:nat->term):=And (conditions f) (state f (f 16) (f 17) (f 18) (f 19)).
Definition construct G f (HI:derives G (inputs f)) : derives G (result f).
Proof. eapply (run G f (f 16) (f 17) (f 18) (f 19));[eapply and_left;exact HI|eapply and_right;exact HI]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 20 (Imp (inputs (fun z=>Var (19-z))) (result (fun z=>Var (19-z)))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 20 apply all_intro;apply imp_intro,construct,here. Defined.
End ArithmeticFixedHistoryFold.
Print Assumptions ArithmeticFixedHistoryFold.closed.
Print Assumptions ArithmeticFixedHistoryFold.run.
