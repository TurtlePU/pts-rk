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
Module ArithmeticSourceWindowBudget.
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
Definition first_model G e a (H:derives G (W.stage e a)):derives G (conditions (W.input a)).
Proof. eapply and_left;do 8 eapply and_right;exact H. Defined.
Definition last_model G e a (H:derives G (W.stage e a)):derives G (conditions (W.output a)).
Proof. do 9 eapply and_right;exact H. Defined.
Definition checker_start G e a (H:derives G (W.stage e a)):derives G (Le (e 0) (a 2)).
Proof. eapply and_left;do 4 eapply and_right;exact H. Defined.
Definition syntax_start G e a (H:derives G (W.stage e a)):derives G (Le (syntax_bound (W.input a)) (a 2)).
Proof. eapply and_left;do 5 eapply and_right;exact H. Defined.
Definition normal_start G e a (H:derives G (W.stage e a)):derives G (Le (normal_bound (W.input a)) (a 2)).
Proof. eapply and_left;do 6 eapply and_right;exact H. Defined.
Definition output_bound G e a (H:derives G (W.stage e a)):derives G (Le (a 3) (worker_bound (W.output a))).
Proof. eapply and_left;do 7 eapply and_right;exact H. Defined.
Theorem repeated k G h M b T i j x y (Sg:derives G (ArithmeticTowerSyntax.segment h M b T))
 (L:derives G (Le (Fixed.advance k i) j)) (H:derives G (Le j h))
 (X:derives G (ArithmeticBoundedDigits.digitF T b i x)) (Y:derives G (ArithmeticBoundedDigits.digitF T b j y)):
 derives G (Le (Bounds.iterate k x) y).
Proof.
 pose proof (transitive _ _ _ _ L H) as I.
 pose proof (renaming _ _ S Sg) as SG;rewrite Rows.segment_rename in SG.
 pose proof (renaming _ _ S L) as SL;cbn [rename_formula] in SL;rewrite Fixed.advance_rename in SL.
 pose proof (renaming _ _ S H) as SH;pose proof (renaming _ _ S I) as SI;cbn [rename_formula] in SI;rewrite Fixed.advance_rename in SI.
 pose proof (renaming _ _ S X) as SX;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in SX.
 pose proof (renaming _ _ S Y) as SY;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in SY.
 eapply ex_elim;[exact (Rows.node_digits _ _ _ _ _ (Rows.segment_node _ _ _ _ _ _ Sg I))|].
 unfold shift_formula;cbn [rename_formula];rewrite Bounds.iterate_rename.
 match goal with |-derives ?J _=>assert (D:derives J (ArithmeticBoundedDigits.digitF (shift_term T) (shift_term b) (Fixed.advance k (shift_term i)) (Var 0))) by
  (replace (Fixed.advance k (shift_term i)) with (shift_term (Fixed.advance k i)) by (unfold shift_term;apply Fixed.advance_rename);eapply and_right;apply here) end.
 eapply left_equality;[eapply Fixed.repeated;[apply under;exact SG|apply under;exact SI|exact D|apply under;exact SX]|].
 eapply ArithmeticWorkerBodyEnvironment.digit_order;[apply under;exact SG|apply under;exact SL|apply under;exact SH|exact D|apply under;exact SY].
Defined.
Theorem pays k G e a c (H:derives G (W.stage e a)) (K:derives G (Le (numeral k) c))
 (L:derives G (Le (Add (a 0) c) (a 1))): derives G (Le (Bounds.iterate k (a 2)) (worker_bound (W.output a))).
Proof.
 eapply transitive;[|exact (output_bound _ _ _ H)];eapply repeated.
 - eapply and_left;exact H.
 - eapply left_equality;[apply symmetry,Fixed.advance_add|];eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact K|exact L].
 - eapply and_left;eapply and_right;exact H.
 - eapply and_left;do 2 eapply and_right;exact H.
 - eapply and_left;do 3 eapply and_right;exact H.
Defined.
Definition includes G e a c (H:derives G (W.stage e a)) (L:derives G (Le (Add (a 0) c) (a 1))):
 derives G (Transfer.includes (W.input a) (W.output a)).
Proof.
 pose proof (pays 0 _ _ _ _ H (ArithmeticOrderDeductions.zero _ _) L) as B.
 apply and_intro;[apply Transfer.joint;exact (first_model _ _ _ H)|apply and_intro;[apply Transfer.joint;exact (last_model _ _ _ H)|]].
 apply and_intro.
 - eapply transitive;[exact (syntax_start _ _ _ H)|];eapply transitive;[exact B|apply Models.syntax_cover].
 - eapply transitive;[exact (normal_start _ _ _ H)|];eapply transitive;[exact B|apply Models.normal_cover].
Defined.
Definition cost G j r cs c (H:derives G (Eq (pair_term j (pair_term r cs)) c)):derives G (Le (numeral 256) c).
Proof.
 eapply right_equality;[exact H|];unfold pair_term at 1.
 eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 eapply left_equality;[apply (ArithmeticNumeralDeductions.multiply 16 16)|].
 apply (ArithmeticProductComparison.monotone G (numeral 16) _ (numeral 16) _).
 all: eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 all: eapply transitive;[apply (ArithmeticNumeralDeductions.order 32 16);lia|apply ArithmeticPairDeductions.tag_bound].
Defined.
End ArithmeticSourceWindowBudget.
Print Assumptions ArithmeticSourceWindowBudget.pays.
Print Assumptions ArithmeticSourceWindowBudget.cost.
