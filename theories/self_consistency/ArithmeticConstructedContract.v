(** Fully constructed quantitative beta contraction inside EA. Forty-seven auxiliary models and the exact node-count witness are constructed from the original inputs; five actual output models and the structural count bound remain in the bounded conclusion. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticConstructedContractInput ArithmeticConstructedContractSyntax ArithmeticConstructedContractValues ArithmeticCountedModelSyntax ArithmeticCountedModelBridge ArithmeticStandardExtensionModels ArithmeticModelTelescope ArithmeticTermNodesSyntax.
Module ArithmeticConstructedContract.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticConstructedContractInput.ArithmeticConstructedContractInput ArithmeticConstructedContractSyntax.ArithmeticConstructedContractSyntax.
Definition with_models G B R N H S n t j A c v b f g (HI:derives G (inputs B R N H S n t j A c v b))
 (HF:derives G (ArithmeticCountedModelSyntax.point B f)) (HG:derives G (ArithmeticStandardExtensionModels.point B f g)) : derives G (package B n t j c b).
Proof.
 pose proof (ArithmeticConstructedContractValues.node_count G B R N H S n t j A c v b f g HI HF HG) as V.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite ArithmeticCountedModelSyntax.point_rename in PF.
 pose proof (renaming _ _ Datatypes.S HG) as PG;rewrite ArithmeticStandardExtensionModels.point_rename in PG.
 unfold ArithmeticTermNodesSyntax.result in V;eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite package_rename.
 eapply (ArithmeticConstructedContractValues.finish _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term n) (shift_term t) (shift_term j) (shift_term A) (shift_term c) (shift_term v) (shift_term b) (fun k=>shift_term (f k)) (fun k=>shift_term (g k)) (Var 0));[apply under;exact PI|apply under;exact PF|apply under;exact PG|eapply and_right;eapply and_right;apply here].
Defined.
Definition with_counted G B R N H S n t j A c v b f (HI:derives G (inputs B R N H S n t j A c v b))
 (HF:derives G (ArithmeticCountedModelSyntax.point B f)) : derives G (package B n t j c b).
Proof.
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests B f) G _ HI) as PI.
 rewrite ArithmeticStandardExtensionModels.requests_length in PI;unfold raise in PI;rewrite inputs_rename in PI.
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests B f) G _ HF) as PF.
 rewrite ArithmeticStandardExtensionModels.requests_length in PF;unfold raise in PF;rewrite ArithmeticCountedModelSyntax.point_rename in PF.
 apply (ArithmeticStandardExtensionModels.use_point G B f (package B n t j c b));unfold raise;rewrite package_rename.
 eapply (with_models _ (up 7 B) (up 7 R) (up 7 N) (up 7 H) (up 7 S) (up 7 n) (up 7 t) (up 7 j) (up 7 A) (up 7 c) (up 7 v) (up 7 b) (fun k=>up 7 (f k)) (fun k=>Var (6-k)));[apply under;exact PI|apply under;exact PF|apply here].
Defined.
Definition transport G B R N H S n t j A c v b (HI:derives G (inputs B R N H S n t j A c v b)) : derives G (package B n t j c b).
Proof.
 pose proof (ArithmeticModelTelescope.push (ArithmeticCountedModelSyntax.requests B) G _ HI) as PI.
 rewrite ArithmeticCountedModelSyntax.requests_length in PI;unfold raise in PI;rewrite inputs_rename in PI.
 apply (ArithmeticCountedModelBridge.use_point G B (package B n t j c b));unfold raise;rewrite package_rename.
 eapply (with_counted _ (up 40 B) (up 40 R) (up 40 N) (up 40 H) (up 40 S) (up 40 n) (up 40 t) (up 40 j) (up 40 A) (up 40 c) (up 40 v) (up 40 b) (fun k=>Var (39-k)));[apply under;exact PI|apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 12 (Imp (inputs (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)) (package (Var 11) (Var 6) (Var 5) (Var 4) (Var 2) (Var 0))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 12 apply all_intro;apply imp_intro;eapply (transport _ (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));apply here. Defined.

End ArithmeticConstructedContract.
