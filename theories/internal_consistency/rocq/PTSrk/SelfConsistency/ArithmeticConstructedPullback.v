(** Construct genuine finite model certificates for quantitative pullback using the existing bounded model constructors. Auxiliary tables are eliminated; no semantic correctness or node-count premise is introduced. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticConstructedPullbackSyntax ArithmeticConstructedNormalStepInput ArithmeticModelTelescope ArithmeticCountedModelSyntax ArithmeticCountedModelBridge ArithmeticStandardExtensionModels ArithmeticPullbackBounds ArithmeticStandardProgressBounds ArithmeticNormalStepProgram ArithmeticOriginalStepProgram ArithmeticFiniteSetActions ArithmeticConstructedPullbackProgress.
Module ArithmeticConstructedPullback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticModelTelescope.ArithmeticModelTelescope ArithmeticConstructedPullbackSyntax.ArithmeticConstructedPullbackSyntax ArithmeticConstructedNormalStepInput.ArithmeticConstructedNormalStepInput.
Definition with_counted G B R N H S X n t j u v f
 (HI:derives G (inputs B R N H S X n t j u v))
 (Mf:derives G (ArithmeticCountedModelSyntax.point B f))
 : derives G (package B n t j u v).
Proof.
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests B f) G _ HI) as PHI;rewrite ArithmeticStandardExtensionModels.requests_length in PHI;unfold raise in PHI.
 rewrite inputs_rename in PHI.
 repeat progress (cbn [map_request rename_term] in PHI;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PHI).
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests B f) G _ Mf) as PMf;rewrite ArithmeticStandardExtensionModels.requests_length in PMf;unfold raise in PMf.
 rewrite ArithmeticCountedModelSyntax.point_rename in PMf.
 repeat progress (cbn [map_request rename_term] in PMf;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMf).
 apply (ArithmeticStandardExtensionModels.use_point G B f (package B n t j u v));unfold raise;rewrite package_rename.
 eapply (ArithmeticConstructedPullbackProgress.with_small _ (up 7 B) (up 7 R) (up 7 N) (up 7 H) (up 7 S) (up 7 X) (up 7 n) (up 7 t) (up 7 j) (up 7 u) (up 7 v) (fun i=>up 7 (f i)) (fun i=>Var (6-i))).
 - apply under;exact PHI.
 - apply under;exact PMf.
 - apply here.
Defined.
Definition transport G B R N H S X n t j u v
 (HI:derives G (inputs B R N H S X n t j u v))
 : derives G (package B n t j u v).
Proof.
 pose proof (ArithmeticModelTelescope.push (ArithmeticCountedModelSyntax.requests B) G _ HI) as PHI;rewrite ArithmeticCountedModelSyntax.requests_length in PHI;unfold raise in PHI.
 rewrite inputs_rename in PHI.
 repeat progress (cbn [map_request rename_term] in PHI;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PHI).
 apply (ArithmeticCountedModelBridge.use_point G B (package B n t j u v));unfold raise;rewrite package_rename.
 eapply (with_counted _ (up 40 B) (up 40 R) (up 40 N) (up 40 H) (up 40 S) (up 40 X) (up 40 n) (up 40 t) (up 40 j) (up 40 u) (up 40 v) (fun i=>Var (39-i))).
 - apply under;exact PHI.
 - apply here.
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 11 (Imp (inputs (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)) (package (Var 10) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 11 apply all_intro;apply imp_intro;eapply (transport _ (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));apply here. Defined.

End ArithmeticConstructedPullback.
