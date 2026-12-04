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
Module ArithmeticSourceLeafRules.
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

Definition source_fact G e cl op xs j (J:j<length (premises cl)) (E:nth j (premises cl) Zero=invoke op xs)
 (F:derives G (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate (e 1) (Succ (e 0))) (premises cl))):
 derives G (fact (e 1) (Succ (e 0)) op xs).
Proof. pose proof (ArithmeticClauseArguments.value_nth (premises cl) G _ j J F) as K;rewrite E,ArithmeticHornInstanceSyntax.predicate_inst in K;exact K. Defined.
Definition sort G e c z C g v (M:ArithmeticSourceTreeInduction.certificate G e) (K:derives G (Le (numeral 256) c))
 (N:derives G (fact (e 1) (Succ (e 0)) Natural [g;v])) : derives G (ArithmeticSourcePacketWindow.covered e c (tj z C (sort g) (sort (nc 0)))).
Proof.
 apply (ArithmeticSourcePacketIntroduction.close _ false _ _ _ _ _ g);intros J f a move L SL Sg PX.
 pose proof (move _ M) as MM;rewrite model_rename in MM.
 pose proof (move _ N) as NN;rewrite fact_rename in NN.
 unfold ArithmeticSourcePacketAccess.value,ArithmeticTypedSourcePackets.sort;rewrite !ArithmeticArgumentPruning.unary_rename.
 eapply (ArithmeticSourceWindowLeaves.sort_at J (acted f e) a (rename_term f c) (rename_term f z) (rename_term f C) (rename_term f g) (rename_term f v));[exact MM|exact Sg|exact SL|exact (move _ K)|exact PX|exact NN].
Defined.
Definition variable G e c z C n d i A (M:ArithmeticSourceTreeInduction.certificate G e) (K:derives G (Le (numeral 256) c))
 (Z:derives G (fact (e 1) (Succ (e 0)) Natural [z;n])) (N:derives G (fact (e 1) (Succ (e 0)) Natural [d;i]))
 (GI:derives G (Le (Succ i) n)) (LK:derives G (fact (e 1) (Succ (e 0)) Lookup [C;i;A])):
 derives G (ArithmeticSourcePacketWindow.covered e c (tj z C (unary TVar d) A)).
Proof.
 apply (ArithmeticSourcePacketIntroduction.close _ false _ _ _ _ _ d);intros J f a move L SL Sg PX.
 pose proof (move _ M) as MM;rewrite model_rename in MM.
 pose proof (move _ Z) as ZZ;rewrite fact_rename in ZZ.
 pose proof (move _ N) as NN;rewrite fact_rename in NN.
 pose proof (move _ LK) as LL;rewrite fact_rename in LL.
 unfold ArithmeticSourcePacketAccess.value;rewrite ArithmeticArgumentPruning.unary_rename.
 eapply (ArithmeticSourceWindowLeaves.variable_at J (acted f e) a (rename_term f c) (rename_term f z) (rename_term f C) (rename_term f d) (rename_term f i) (rename_term f A));[exact MM|exact Sg|exact SL|exact (move _ K)|exact PX|exact NN| |exact LL].
 eapply right_equality;[eapply ArithmeticNaturalFunctionality.natural_unique;[exact MM|exact ZZ|eapply and_left;exact PX]|exact (move _ GI)].
Defined.
Theorem rule_sort env:ArithmeticSourceTreeInduction.local ArithmeticSourcePacketWindow.template env ArithmeticCheckerRules.rule_sort (fst (snd (snd ArithmeticSourceTreeInduction.all_layouts))).
Proof.
 intros G e c cs H M E T C B V F;rewrite ArithmeticSourcePacketWindow.template_exact;eapply sort.
 - exact M.
 - eapply ArithmeticSourceWindowBudget.cost;exact E.
 - eapply (source_fact _ _ ArithmeticCheckerRules.rule_sort Natural [Var 4;Var 5] 2);[cbn;lia|reflexivity|exact V].
Qed.
Theorem rule_variable env:ArithmeticSourceTreeInduction.local ArithmeticSourcePacketWindow.template env ArithmeticCheckerRules.rule_variable (fst (snd (snd (snd ArithmeticSourceTreeInduction.all_layouts)))).
Proof.
 intros G e c cs H M E T C B V F;rewrite ArithmeticSourcePacketWindow.template_exact;eapply variable.
 - exact M.
 - eapply ArithmeticSourceWindowBudget.cost;exact E.
 - eapply (source_fact _ _ ArithmeticCheckerRules.rule_variable Natural [Var 0;Var 2] 0);[cbn;lia|reflexivity|exact V].
 - eapply (source_fact _ _ ArithmeticCheckerRules.rule_variable Natural [Var 4;Var 5] 2);[cbn;lia|reflexivity|exact V].
 - eapply and_left;exact B.
 - eapply (source_fact _ _ ArithmeticCheckerRules.rule_variable Lookup [Var 1;Var 5;Var 6] 3);[cbn;lia|reflexivity|exact V].
Qed.
End ArithmeticSourceLeafRules.
Print Assumptions ArithmeticSourceLeafRules.rule_sort.
Print Assumptions ArithmeticSourceLeafRules.rule_variable.
