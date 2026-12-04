(** Lookup agreement is preserved by extending both normalized contexts with
    the same domain, without assuming totality in either finite table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticSourcePremiseInduction ArithmeticTypedSourceImagePrefix ArithmeticTypedModelSyntax ArithmeticTypedLiftModelActions ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePacketWindow ArithmeticAdditionOrder.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyEnvironment ArithmeticWorkerBodyRows ArithmeticTermTowerBounds ArithmeticTowerFixedIteration ArithmeticTypedSourceTransfer ArithmeticTowerRowSyntax ArithmeticNumeralDeductions ArithmeticProductComparison.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowBudget ArithmeticSourcePacketAccess ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImageContext ArithmeticNormalizedProgram.
From PTSrk.SelfConsistency Require Import ArithmeticSourceLeafBudget ArithmeticNaturalHeadRecovery ArithmeticNaturalFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowLeaves ArithmeticSourceStructuralRules ArithmeticSourcePacketIntroduction ArithmeticSourceTreeInduction ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticBottomReadback ArithmeticSourceJudgmentFields ArithmeticSourceRootReserve.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomObservation ArithmeticSourceModelWitnesses ArithmeticTypedSourceTreeViews.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomModels ArithmeticSourceModelWitnesses ArithmeticTypedSourceLambda.
From PTSrk.SelfConsistency Require Import ArithmeticSourceLocations ArithmeticSourceBinderSchedule.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageConstruction ArithmeticAdditionAssociativity ArithmeticDomainSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageSelection ArithmeticGroundHornSyntax ArithmeticTypedSourceLambda.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationReserve ArithmeticTypedSourceApplicationDispatch ArithmeticTypedSourceApplicationCases
 ArithmeticTypedSourceSuppliedApplication ArithmeticTypedSourceWorkerTransfer ArithmeticTypedSourceImageContext
 ArithmeticSourceCommonImages ArithmeticTypedSingleSetup ArithmeticSourceLeafRules ArithmeticSourceStructuralRules.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceFunctionHeads ArithmeticTypedLiftSetup ArithmeticTypedSourceBinderPackets.
From PTSrk.SelfConsistency Require Import ArithmeticContextLookupComplete ArithmeticContextLookupModelSyntax ArithmeticLookupFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePrefixAgreement ArithmeticLookupValues ArithmeticLookupViews ArithmeticLookupCases ArithmeticCallArguments ArithmeticShiftFunctionality.
Module ArithmeticTypedSourceBinderAgreement.
Import ArithmeticLookupCases.ArithmeticLookupCases ArithmeticCallArguments.ArithmeticCallArguments ArithmeticTypedSourcePrefixAgreement.ArithmeticTypedSourcePrefixAgreement.
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Import ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.

Definition paired G P n D F j k t s u v (M:derives G (conditions P)) (AG:derives G (agree P n D F))
 (HI:derives G (Le (Succ j) n)) (E:derives G (Eq j k))
 (L:derives G (lookup P D j t)) (R:derives G (lookup P F k s))
 (S0:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Shift [Zero;t;u])) (S1:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Shift [Zero;s;v])):derives G (Eq u v).
Proof.
 assert (A:derives G (Eq t s)).
 { eapply (use_lookup _ _ _ _ _ j);[exact AG|exact HI|exact L|].
   eapply three_equal;[apply eq_reflexivity|apply symmetry;exact E|apply eq_reflexivity|exact R]. }
 eapply ArithmeticShiftFunctionality.shift_unique;[exact (original_model G P M)|exact S0|].
 eapply three_equal;[apply eq_reflexivity|apply symmetry;exact A|apply eq_reflexivity|exact S1].
Defined.
Definition successor G P n D F A j t u v (M:derives G (conditions P)) (AG:derives G (agree P n D F))
 (HI:derives G (Le (Succ j) n)) (L:derives G (lookup P D j t))
 (S0:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Shift [Zero;t;u])) (R:derives G (lookup P (ext F A) (Succ j) v)):
 derives G (Eq u v).
Proof.
 pose proof (ArithmeticLookupViews.lookup_view G _ _ F A (Succ j) v (original_model G P M) R) as X.
 eapply or_elim;[exact X|apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|eapply and_left;apply here]|].
 let x:=fresh "row" in match goal with |-derives (?F::?G) _=>pose proof (here G F) as x;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact x] end.
 unfold raise;cbn [rename_formula].
 pose (guard:=ArithmeticLookupViews.successor_view (syntax_bound P) (syntax_table P) F (Succ j) v).
 pose proof (push 2 (syntax_bound P) _ _ (under _ guard _ M)) as MM;unfold raise in MM;rewrite conditions_rename in MM.
 pose proof (push 2 (syntax_bound P) _ _ (under _ guard _ AG)) as AA;unfold raise in AA;rewrite agree_rename in AA.
 pose proof (push 2 (syntax_bound P) _ _ (under _ guard _ HI)) as II;unfold raise in II;cbn [rename_formula rename_term] in II.
 pose proof (push 2 (syntax_bound P) _ _ (under _ guard _ L)) as LL;unfold raise in LL;rewrite lookup_rename in LL.
 pose proof (push 2 (syntax_bound P) _ _ (under _ guard _ S0)) as SX;unfold raise in SX;rewrite fact_rename in SX.
 eapply (paired _ (up_parameters 2 P) (up 2 n) (up 2 D) (up 2 F) (up 2 j) (Var 0) (up 2 t) (Var 1)).
 - apply under;exact MM.
 - apply under;exact AA.
 - apply under;exact II.
 - eapply imp_elim;[apply arithmetic,successor_injective|eapply and_left;apply here].
 - apply under;exact LL.
 - eapply and_left;eapply and_right;apply here.
 - apply under;exact SX.
 - do 2 eapply and_right;apply here.
Defined.
Definition concrete G P n D F A i u v (M:derives G (conditions P)) (AG:derives G (agree P n D F))
 (HI:derives G (Le (Succ i) (Succ n))) (L:derives G (lookup P (ext D A) i u)) (R:derives G (lookup P (ext F A) i v)):derives G (Eq u v).
Proof.
 pose proof (ArithmeticLookupViews.lookup_view G _ _ D A i u (original_model G P M) L) as X.
 eapply or_elim;[exact X| |].
 - apply symmetry;eapply ArithmeticLookupValues.zero_value;[apply under;exact (original_model G P M)|eapply and_right;apply here|].
   eapply three_equal;[apply eq_reflexivity|eapply and_left;apply here|apply eq_reflexivity|apply under;exact R].
 - let x:=fresh "row" in match goal with |-derives (?F::?G) _=>pose proof (here G F) as x;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact x] end.
   unfold raise;cbn [rename_formula].
   pose (guard:=ArithmeticLookupViews.successor_view (syntax_bound P) (syntax_table P) D i u).
   pose proof (push 2 (syntax_bound P) _ _ (under _ guard _ M)) as MM;unfold raise in MM;rewrite conditions_rename in MM.
   pose proof (push 2 (syntax_bound P) _ _ (under _ guard _ AG)) as AA;unfold raise in AA;rewrite agree_rename in AA.
   pose proof (push 2 (syntax_bound P) _ _ (under _ guard _ (reflects _ _ _ HI))) as II;unfold raise in II;cbn [rename_formula] in II.
   pose proof (push 2 (syntax_bound P) _ _ (under _ guard _ R)) as RR;unfold raise in RR;rewrite lookup_rename in RR;unfold ext in RR;rewrite binary_rename in RR.
   eapply (successor _ (up_parameters 2 P) (up 2 n) (up 2 D) (up 2 F) (up 2 A) (Var 0) (Var 1)).
   + apply under;exact MM.
   + apply under;exact AA.
   + eapply left_equality;[eapply and_left;apply here|apply under;exact II].
   + eapply and_left;eapply and_right;apply here.
   + do 2 eapply and_right;apply here.
   + eapply three_equal;[apply eq_reflexivity|eapply and_left;apply here|apply eq_reflexivity|apply under;exact RR].
Defined.
Theorem extend G P n D F A (M:derives G (conditions P)) (AG:derives G (agree P n D F)):derives G (agree P (Succ n) (ext D A) (ext F A)).
Proof.
 pose proof (push 3 (syntax_bound P) G _ M) as MM;unfold raise in MM;rewrite conditions_rename in MM.
 pose proof (push 3 (syntax_bound P) G _ AG) as AA;unfold raise in AA;rewrite agree_rename in AA.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro.
 eapply (concrete _ (up_parameters 3 P) (up 3 n) (up 3 D) (up 3 F) (up 3 A));
 [do 3 apply under;exact MM|do 3 apply under;exact AA|do 2 apply under;apply here|apply under,here|apply here].
Defined.
End ArithmeticTypedSourceBinderAgreement.
Print Assumptions ArithmeticTypedSourceBinderAgreement.extend.
