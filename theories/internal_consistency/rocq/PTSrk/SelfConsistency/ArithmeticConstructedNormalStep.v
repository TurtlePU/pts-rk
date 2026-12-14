(** Fully constructed quantitative standardization after an accepted normal step. Construct the independent original-step model, derive the literal step bridge, and reuse the checked general one-step theorem. All forty-eight auxiliary models and the whole-source structural count are constructed inside EA. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticConstructedNormalStepInput ArithmeticConstructedStepInput ArithmeticConstructedStep ArithmeticConstructedContractSyntax ArithmeticNormalOriginal ArithmeticOriginalStepProgram.
Module ArithmeticConstructedNormalStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticConstructedNormalStepInput.ArithmeticConstructedNormalStepInput ArithmeticConstructedContractSyntax.ArithmeticConstructedContractSyntax.

Definition with_original G B R N H S Q n start j s u U
 (HI:derives G (inputs B R N H S Q n start j s u))
 (MO:derives G (ArithmeticOriginalStepProgram.model B R (Succ B) U)) : derives G (package B n start j s u).
Proof.
 eapply ArithmeticConstructedStep.transport.
 unfold ArithmeticConstructedStepInput.inputs.
 apply and_intro;[exact (original_model G B R N H S Q n start j s u HI)|].
 apply and_intro;[exact (normal_model G B R N H S Q n start j s u HI)|].
 apply and_intro;[exact (head_model G B R N H S Q n start j s u HI)|].
 apply and_intro;[exact (standard_model G B R N H S Q n start j s u HI)|].
 apply and_intro;[exact MO|].
 apply and_intro;[exact (scope G B R N H S Q n start j s u HI)|].
 apply and_intro;[|exact (source G B R N H S Q n start j s u HI)].
 eapply ArithmeticNormalOriginal.same_carrier;[exact (normal_model G B R N H S Q n start j s u HI)|exact (step_model G B R N H S Q n start j s u HI)|exact MO|exact (step G B R N H S Q n start j s u HI)].
Defined.
Definition transport G B R N H S Q n start j s u
 (HI:derives G (inputs B R N H S Q n start j s u)) : derives G (package B n start j s u).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 eapply ex_elim;[exact (ArithmeticOriginalStepProgram.exists_model G B R (Succ B))|].
 unfold shift_formula;rewrite package_rename.
 eapply (with_original _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term Q) (shift_term n) (shift_term start) (shift_term j) (shift_term s) (shift_term u) (Var 0));[apply under;exact PI|eapply and_right;apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 11
 (Imp (inputs (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))
 (package (Var 10) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 11 apply all_intro;apply imp_intro;eapply (transport _ (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));apply here. Defined.

End ArithmeticConstructedNormalStep.
