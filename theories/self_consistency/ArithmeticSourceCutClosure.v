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
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomModels ArithmeticTowerDigitGrowth ArithmeticWorkerBodyRows ArithmeticHalvingDeductions ArithmeticHalvingOrder.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomSegment ArithmeticCutTreeBudget ArithmeticTowerDeductions ArithmeticCutCheckerTrace ArithmeticDoubleTowerDomain ArithmeticDomainSyntax ArithmeticSourceLeafRules ArithmeticSourceStructuralRules.
Module ArithmeticSourceCutClosure.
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

Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.

Import ArithmeticClauseInvariant.ArithmeticClauseInvariant.

Fixpoint at_clause k cs : ArithmeticSourceTreeInduction.layouts cs->Type:=match cs return ArithmeticSourceTreeInduction.layouts cs->Type with
 |nil=>fun _=>unit|c::rest=>fun shapes=>match k with 0=>ArithmeticSourceTreeInduction.local ArithmeticSourcePacketWindow.template ArithmeticSourceBottomObservation.ambient c (fst shapes)|S n=>at_clause n rest (snd shapes) end end.
Definition duty k:=at_clause k ArithmeticCheckerRules.rules ArithmeticSourceTreeInduction.all_layouts.
Record remaining:=Remaining {product:duty 4;abstraction:duty 5;application:duty 6;beta:duty 11;
 product_equality:duty 12;abstraction_equality:duty 13;application_equality:duty 14}.
Definition all_cases (C:remaining):ArithmeticSourceTreeInduction.rule_cases ArithmeticSourcePacketWindow.template ArithmeticSourceBottomObservation.ambient.
Proof.
 split;[apply ArithmeticSourceStructuralRules.rule_empty|split;[apply ArithmeticSourceStructuralRules.rule_extend|split;[apply ArithmeticSourceLeafRules.rule_sort|split;[apply ArithmeticSourceLeafRules.rule_variable|]]]].
 split;[exact (product C)|split;[exact (abstraction C)|split;[exact (application C)|]]].
 split;[apply ArithmeticSourceStructuralRules.rule_conversion|split;[apply ArithmeticSourceStructuralRules.rule_reflexivity|split;[apply ArithmeticSourceStructuralRules.rule_symmetry|split;[apply ArithmeticSourceStructuralRules.rule_transitivity|]]]].
 split;[exact (beta C)|split;[exact (product_equality C)|split;[exact (abstraction_equality C)|split;[exact (application_equality C)|split;[apply ArithmeticSourceStructuralRules.rule_equality_conversion|exact tt]]]]].
Defined.
Definition from_available G w R c t h (C:remaining) (MR:derives G (model w R (Succ w)))
 (F:derives G (fact R (Succ w) Tree [c;ArithmeticTypedSourceTreeViews.bottom_claim t])) (H:derives G (ArithmeticHalvingDeductions.half w h))
 (AV:derives G (ArithmeticTowerSyntax.available h)):derives G Bot.
Proof.
 pose (f:=fun z=>3+z);pose proof (renaming _ _ f MR) as MM;rewrite model_rename in MM.
 pose proof (renaming _ _ f F) as FF;rewrite fact_rename in FF;cbn [map] in FF;rewrite ArithmeticTypedSourceTreeViews.claim_rename in FF.
 pose proof (renaming _ _ f H) as HH.
 eapply (ArithmeticQuantifierBlocks.eliminate_block 3);[|exact AV].
 eapply (ArithmeticSourceBottomSegment.from_segment _ (up 3 w) (up 3 R) (up 3 c) (up 3 t) (up 3 h) (Var 2) (Var 1) (Var 0) (all_cases C));
 [apply under;exact MM|apply under;exact FF|apply here|apply under;exact HH].
Defined.
Theorem from_cut G w R c t (C:remaining) (MR:derives G (model w R (Succ w)))
 (F:derives G (fact R (Succ w) Tree [c;ArithmeticTypedSourceTreeViews.bottom_claim t])) (D:derives G (ArithmeticCutTreeBudget.cut w)):derives G Bot.
Proof.
 rewrite ArithmeticCutTreeBudget.cut_shape in D.
 pose proof (renaming _ _ S MR) as MM;rewrite model_rename in MM;pose proof (renaming _ _ S F) as FF;rewrite fact_rename in FF;cbn [map] in FF;rewrite ArithmeticTypedSourceTreeViews.claim_rename in FF.
 eapply ex_elim;[exact D|];eapply from_available;[exact C|apply under;exact MM|apply under;exact FF|eapply and_left;apply here|
 eapply (ArithmeticTowerDeductions.exists_available _ 0);eapply and_right;apply here].
Qed.
Definition from_root G w R p (C:remaining) (MR:derives G (model w R (Succ w)))
 (F:derives G (ArithmeticTypedSourceTreeViews.root w R p)) (D:derives G (ArithmeticCutTreeBudget.cut w)):derives G Bot.
Proof.
 pose proof (push 3 w G _ MR) as MM;unfold raise in MM;rewrite model_rename in MM.
 pose proof (push 3 w G _ D) as DD;unfold raise,ArithmeticCutTreeBudget.cut in DD;rewrite ArithmeticCutTreeBudget.at_value_rename in DD.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact F];eapply from_cut;[exact C|apply under;exact MM|eapply and_right;apply here|apply under;exact DD].
Defined.
Definition from_trace G (C:remaining) (Wcut:derives G (ArithmeticDomainSyntax.domain_at ArithmeticDoubleTowerDomain.domain 0))
 (A:derives G (embed ArithmeticCheckerArithmetization.A)):derives G Bot.
Proof.
 pose proof (renaming _ _ S Wcut) as K;rewrite ArithmeticDomainSyntax.at_rename in K.
 eapply ex_elim;[exact (ArithmeticTypedSourceTreeViews.binary_root G A)|];eapply from_root;[exact C|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here|].
 apply under;change (derives (map (rename_formula S) G) (ArithmeticCutTreeBudget.at_value ArithmeticDoubleTowerDomain.domain (Var 1)));rewrite ArithmeticCutTreeBudget.at_var;exact K.
Defined.
(** The remaining premises are the seven genuine constructor transitions of the structural induction. *)
Theorem derive (C:remaining):derives [] ArithmeticCutCheckerTrace.consistency.
Proof.
 rewrite ArithmeticCutCheckerTrace.consistency_shape;apply all_intro,imp_intro,all_intro,imp_intro,imp_intro.
 eapply from_trace;[exact C|apply under,here|].
 eapply backward;[eapply ArithmeticCutCheckerTrace.matrix_equivalence;[apply under,here|]|apply here].
 apply assumption;cbn [In map];right;right;left;unfold shift_formula;rewrite ArithmeticDomainSyntax.at_rename;reflexivity.
Qed.
End ArithmeticSourceCutClosure.
Print Assumptions ArithmeticSourceCutClosure.from_cut.
Print Assumptions ArithmeticSourceCutClosure.derive.
