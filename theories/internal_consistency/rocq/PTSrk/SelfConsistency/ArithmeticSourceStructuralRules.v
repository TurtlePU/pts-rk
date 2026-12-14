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
From PTSrk.SelfConsistency Require Import ArithmeticSourcePacketAccess.
From PTSrk.SelfConsistency Require Import ArithmeticSourceJudgmentFields ArithmeticSourceTreeInduction.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePacketIntroduction ArithmeticSourceConversion.
Module ArithmeticSourceStructuralRules.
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
Import ArithmeticSourcePacketAccess.ArithmeticSourcePacketAccess.

Import ArithmeticSourceJudgmentFields.ArithmeticSourceJudgmentFields.

Import ArithmeticSourcePacketIntroduction.ArithmeticSourcePacketIntroduction.
Module I:=ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Module R:=ArithmeticCheckerRules.ArithmeticCheckerRules.
Definition destination G e a (Sg:derives G (W.stage e a)):derives G (conditions (W.output a)).
Proof. do 9 eapply and_right;exact Sg. Defined.
Definition prior G J b e a c z C t u A f
 (H:derives G (child W.template e c (claim b z C t u A)))
 (move:forall B,derives G B->derives J (rename_formula f B)) (L:bound_fields J (acted f e) a)
 (SL:derives J (Le (Add (a 0) (rename_term f c)) (a 1))) (Sg:derives J (W.stage (acted f e) a))
 (PX:derives J (prefix (acted f e) a (rename_term f z) (rename_term f C))) : derives J
 (value b (W.output a) (a 14) (a 15) (rename_term f t) (rename_term f u) (rename_term f A)).
Proof.
 pose proof (move _ H) as K;rewrite child_rename,claim_rename in K;eapply request;[exact K|exact L|exact SL|exact Sg|exact PX].
Defined.
Local Ltac prior_at b H move L SL Sg PX:=exact (prior _ _ b _ _ _ _ _ _ _ _ _ H move L SL Sg PX).
Definition typed_conversion G e c z C t A B g
 (H:derives G (child W.template e c (tj z C t A))) (Y:derives G (child W.template e c (ej z C A B (sort g)))):
 derives G (W.covered e c (tj z C t B)).
Proof.
 apply (close _ false _ _ _ _ t t B);intros J f a move L SL Sg PX.
 eapply ArithmeticSourceConversion.conversion;[exact (destination _ _ _ Sg)| |].
 - exact (prior G J false e a c z C t t A f H move L SL Sg PX).
 - pose proof (prior G J true e a c z C A B (sort g) f Y move L SL Sg PX) as K;unfold sort in K;rewrite ArithmeticArgumentPruning.unary_rename in K;exact K.
Defined.
Definition refl G e c z C t A (H:derives G (child W.template e c (tj z C t A))):derives G (W.covered e c (ej z C t t A)).
Proof. apply (close _ true);intros J f a move L SL Sg PX;apply Equal.reflexive;exact (prior G J false e a c z C t t A f H move L SL Sg PX). Defined.
Definition sym G e c z C t u A (H:derives G (child W.template e c (ej z C t u A))):derives G (W.covered e c (ej z C u t A)).
Proof. apply (close _ true);intros J f a move L SL Sg PX;apply Equal.symmetric;prior_at true H move L SL Sg PX. Defined.
Definition trans G e c z C t u v A (H:derives G (child W.template e c (ej z C t u A)))
 (Y:derives G (child W.template e c (ej z C u v A))):derives G (W.covered e c (ej z C t v A)).
Proof. apply (close _ true);intros J f a move L SL Sg PX;eapply Equal.transitive;
 [exact (destination _ _ _ Sg)|prior_at true H move L SL Sg PX|prior_at true Y move L SL Sg PX]. Defined.
Definition eq_conversion G e c z C t u A B g
 (H:derives G (child W.template e c (ej z C t u A))) (Y:derives G (child W.template e c (ej z C A B (sort g)))):
 derives G (W.covered e c (ej z C t u B)).
Proof.
 apply (close _ true);intros J f a move L SL Sg PX;eapply ArithmeticSourceConversion.equality_conversion;[exact (destination _ _ _ Sg)| |].
 - prior_at true H move L SL Sg PX.
 - pose proof (prior G J true e a c z C A B (sort g) f Y move L SL Sg PX) as K;unfold sort in K;rewrite ArithmeticArgumentPruning.unary_rename in K;exact K.
Defined.
Definition larger G e c s j (K:derives G (Le s c)) (P:derives G (W.covered e s j)):derives G (W.covered e c j).
Proof.
 pose proof (push 21 (e 2) G _ K) as L;unfold raise in L.
 pose proof (ArithmeticBoundedQuantifierBlocks.fresh 21 (e 2) G _ P) as X.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply imp_elim;[apply under;exact X|].
 eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;apply under;exact L|apply here].
Defined.
Theorem rule_empty ambient:I.local W.template ambient R.rule_empty (fst I.all_layouts).
Proof. intros G e c cs H M E T C B V K;rewrite W.template_exact;apply context_case. Qed.
Theorem rule_extend ambient:I.local W.template ambient R.rule_extend (fst (snd I.all_layouts)).
Proof. intros G e c cs H M E T C B V K;rewrite W.template_exact;apply context_case. Qed.
Theorem rule_conversion ambient:I.local W.template ambient R.rule_conversion (fst (snd (snd (snd (snd (snd (snd (snd I.all_layouts)))))))).
Proof. intros G e c cs H M E T C B V K;rewrite W.template_exact;eapply larger;[eapply I.children_below;exact E|];eapply typed_conversion;[eapply and_left;exact K|eapply and_left;eapply and_right;exact K]. Qed.
Theorem rule_reflexivity ambient:I.local W.template ambient R.rule_reflexivity (fst (snd (snd (snd (snd (snd (snd (snd (snd I.all_layouts))))))))).
Proof. intros G e c cs H M E T C B V K;rewrite W.template_exact;eapply larger;[eapply I.children_below;exact E|];eapply refl;eapply and_left;exact K. Qed.
Theorem rule_symmetry ambient:I.local W.template ambient R.rule_symmetry (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd I.all_layouts)))))))))).
Proof. intros G e c cs H M E T C B V K;rewrite W.template_exact;eapply larger;[eapply I.children_below;exact E|];eapply sym;eapply and_left;exact K. Qed.
Theorem rule_transitivity ambient:I.local W.template ambient R.rule_transitivity (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd I.all_layouts))))))))))).
Proof. intros G e c cs H M E T C B V K;rewrite W.template_exact;eapply larger;[eapply I.children_below;exact E|];eapply trans;[eapply and_left;exact K|eapply and_left;eapply and_right;exact K]. Qed.
Theorem rule_equality_conversion ambient:I.local W.template ambient R.rule_equality_conversion (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd I.all_layouts)))))))))))))))).
Proof. intros G e c cs H M E T C B V K;rewrite W.template_exact;eapply larger;[eapply I.children_below;exact E|];eapply eq_conversion;[eapply and_left;exact K|eapply and_left;eapply and_right;exact K]. Qed.
End ArithmeticSourceStructuralRules.
Print Assumptions ArithmeticSourceStructuralRules.rule_empty.
Print Assumptions ArithmeticSourceStructuralRules.rule_extend.
Print Assumptions ArithmeticSourceStructuralRules.rule_conversion.
Print Assumptions ArithmeticSourceStructuralRules.rule_reflexivity.
Print Assumptions ArithmeticSourceStructuralRules.rule_symmetry.
Print Assumptions ArithmeticSourceStructuralRules.rule_transitivity.
Print Assumptions ArithmeticSourceStructuralRules.rule_equality_conversion.
