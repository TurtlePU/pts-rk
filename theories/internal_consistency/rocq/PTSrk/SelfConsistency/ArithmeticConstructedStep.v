(** Fully constructed bounded EA one-step standardization for arbitrary accepted original annotated steps. All forty-seven auxiliary models and the source node count are constructed. Original-source coverage of the independent step graph is a separate remaining obligation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticConstructedStepInput ArithmeticConstructedContractSyntax ArithmeticConstructedStepValues ArithmeticCountedModelSyntax ArithmeticCountedModelBridge ArithmeticStandardExtensionModels ArithmeticModelTelescope ArithmeticTermNodesSyntax.
Module ArithmeticConstructedStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticConstructedStepInput.ArithmeticConstructedStepInput ArithmeticConstructedContractSyntax.ArithmeticConstructedContractSyntax.
Definition with_models G B R N H S Q n start j s u f g (HI:derives G (inputs B R N H S Q n start j s u))
 (HF:derives G (ArithmeticCountedModelSyntax.point B f)) (HG:derives G (ArithmeticStandardExtensionModels.point B f g)) : derives G (package B n start j s u).
Proof.
 pose proof (ArithmeticConstructedStepValues.node_count G B R N H S Q n start j s u f HI HF) as V.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite ArithmeticCountedModelSyntax.point_rename in PF.
 pose proof (renaming _ _ Datatypes.S HG) as PG;rewrite ArithmeticStandardExtensionModels.point_rename in PG.
 unfold ArithmeticTermNodesSyntax.result in V;eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite package_rename.
 eapply (ArithmeticConstructedStepValues.finish _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term Q) (shift_term n) (shift_term start) (shift_term j) (shift_term s) (shift_term u) (fun k=>shift_term (f k)) (fun k=>shift_term (g k)) (Var 0));[apply under;exact PI|apply under;exact PF|apply under;exact PG|eapply and_right;eapply and_right;apply here].
Defined.
Definition with_counted G B R N H S Q n start j s u f (HI:derives G (inputs B R N H S Q n start j s u)) (HF:derives G (ArithmeticCountedModelSyntax.point B f)) : derives G (package B n start j s u).
Proof.
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests B f) G _ HI) as PI.
 rewrite ArithmeticStandardExtensionModels.requests_length in PI;unfold raise in PI;rewrite inputs_rename in PI.
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests B f) G _ HF) as PF.
 rewrite ArithmeticStandardExtensionModels.requests_length in PF;unfold raise in PF;rewrite ArithmeticCountedModelSyntax.point_rename in PF.
 apply (ArithmeticStandardExtensionModels.use_point G B f (package B n start j s u));unfold raise;rewrite package_rename.
 eapply (with_models _ (up 7 B) (up 7 R) (up 7 N) (up 7 H) (up 7 S) (up 7 Q) (up 7 n) (up 7 start) (up 7 j) (up 7 s) (up 7 u) (fun k=>up 7 (f k)) (fun k=>Var (6-k)));[apply under;exact PI|apply under;exact PF|apply here].
Defined.
Definition transport G B R N H S Q n start j s u (HI:derives G (inputs B R N H S Q n start j s u)) : derives G (package B n start j s u).
Proof.
 pose proof (ArithmeticModelTelescope.push (ArithmeticCountedModelSyntax.requests B) G _ HI) as PI.
 rewrite ArithmeticCountedModelSyntax.requests_length in PI;unfold raise in PI;rewrite inputs_rename in PI.
 apply (ArithmeticCountedModelBridge.use_point G B (package B n start j s u));unfold raise;rewrite package_rename.
 eapply (with_counted _ (up 40 B) (up 40 R) (up 40 N) (up 40 H) (up 40 S) (up 40 Q) (up 40 n) (up 40 start) (up 40 j) (up 40 s) (up 40 u) (fun k=>Var (39-k)));[apply under;exact PI|apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 11 (Imp (inputs (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)) (package (Var 10) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 11 apply all_intro;apply imp_intro;eapply (transport _ (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));apply here. Defined.

End ArithmeticConstructedStep.
