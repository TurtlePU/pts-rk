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
Module ArithmeticSourceLeafBudget.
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
Module Prefix:=ArithmeticTypedSourceImagePrefix.ArithmeticTypedSourceImagePrefix.
Module Images:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Module Equal:=ArithmeticSourceEqualityPackets.ArithmeticSourceEqualityPackets.
Module Models:=ArithmeticTypedModelSyntax.ArithmeticTypedModelSyntax.


Module W:=ArithmeticSourcePacketWindow.ArithmeticSourcePacketWindow.
Module Rows:=ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax.
Module Fixed:=ArithmeticTowerFixedIteration.ArithmeticTowerFixedIteration.
Module Bounds:=ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module Transfer:=ArithmeticTypedSourceTransfer.ArithmeticTypedSourceTransfer.
Module Window:=ArithmeticSourceWindowBudget.ArithmeticSourceWindowBudget.
Module Leaf:=ArithmeticTypedSourceLeafPackets.ArithmeticTypedSourceLeafPackets.
Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Definition assign_fields (n D a T:term) (i:nat):=match i with 0=>n|1=>D|2=>a|_=>T end.
Definition sort_heads n D a:= [invoke Scope [n;sort a];invoke Scope [n;sort (nc 0)];
 query Typing [n;D;sort a;sort (nc 0)];query Typing [n;D;sort (nc 0);sort (nc 0)]]++
 Leaf.leaf_heads false n a++Leaf.leaf_heads false n (nc 0).
Definition variable_heads n D a T:=[invoke Scope [n;unary TVar a];query Typing [n;D;unary TVar a;T]]++Leaf.leaf_heads true n a.
Definition short xs:=Forall (fun t=>Bounds.height t<=256) xs.
Lemma sort_short : short (sort_heads (Var 0) (Var 1) (Var 2)).
Proof. vm_compute;repeat constructor. Qed.
Lemma variable_short : short (variable_heads (Var 0) (Var 1) (Var 2) (Var 3)).
Proof. vm_compute;repeat constructor. Qed.
Definition expression G U B xs (f:nat->term) (K:short xs) (L:forall z,derives G (Le (f z) B))
 (F:derives G (Le (Bounds.iterate 256 B) U)):derives G (Leaf.fits U (map (subst_term f) xs)).
Proof.
 revert K;induction xs as [|x xs IH];intros K;[apply eq_reflexivity|].
 assert (H:Bounds.height x<=256) by (inversion K;assumption).
 apply and_intro;[|apply IH;inversion K;assumption].
 eapply transitive;[apply Bounds.expression_bound;exact L|];eapply transitive;[apply Bounds.height_monotone;exact H|exact F].
Defined.
Definition at_sort G U B n D a (N:derives G (Le n B)) (C:derives G (Le D B)) (A:derives G (Le a B))
 (F:derives G (Le (Bounds.iterate 256 B) U)):derives G (Leaf.fits U (sort_heads n D a)).
Proof.
 apply (expression G U B _ (assign_fields n D a n) sort_short);[intros [|[|[|z]]];assumption|exact F].
Defined.
Definition at_variable G U B n D a T (N:derives G (Le n B)) (C:derives G (Le D B)) (A:derives G (Le a B))
 (T0:derives G (Le T B)) (F:derives G (Le (Bounds.iterate 256 B) U)):derives G (Leaf.fits U (variable_heads n D a T)).
Proof.
 apply (expression G U B _ (assign_fields n D a T) variable_short);[intros [|[|[|z]]];assumption|exact F].
Defined.
Definition scope_size G e a z C (F:derives G (ArithmeticSourcePacketAccess.prefix e a z C)) (Sg:derives G (W.stage e a)):
 derives G (And (Le (a 14) (a 2)) (Le (a 15) (a 2))).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ F)) as WF.
 apply and_intro.
 - eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 0 WF)|exact (Window.normal_start _ _ _ Sg)].
 - eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 1 WF)|exact (Window.normal_start _ _ _ Sg)].
Defined.
Definition syntax_end G a (x:term) (H:derives G (Le x (worker_bound (W.output a)))):derives G (Le x (syntax_bound (W.output a))).
Proof. eapply transitive;[exact H|apply Models.syntax_cover]. Defined.
Definition normal_end G a (x:term) (H:derives G (Le x (worker_bound (W.output a)))):derives G (Le x (normal_bound (W.output a))).
Proof. eapply transitive;[exact H|apply Models.normal_cover]. Defined.
End ArithmeticSourceLeafBudget.
Print Assumptions ArithmeticSourceLeafBudget.at_sort.
Print Assumptions ArithmeticSourceLeafBudget.at_variable.
