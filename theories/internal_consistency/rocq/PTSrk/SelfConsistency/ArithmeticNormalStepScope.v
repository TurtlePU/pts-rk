(** Normal steps preserve literal scope in any genuine output model with the proved elementary capacity. Construct the intermediate original-step model inside EA, then use the actual normal-to-original translation and scope-preservation deduction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOriginalStepScope ArithmeticOriginalStepScopeSyntax ArithmeticOriginalStepProgram ArithmeticNormalOriginal ArithmeticNormalStepProgram ArithmeticNormalizedFacts.
Module ArithmeticNormalStepScope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition with_original G B R N T V Q W U n t u Z
 (MR:derives G (model B R (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V T (Succ N) Q))
 (MU:derives G (model W U (Succ W)))
 (HC:derives G (Le (ArithmeticOriginalStepScopeSyntax.limit B V) W))
 (HS:derives G (fact R (Succ B) Scope [n;t]))
 (HF:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;u]))
 (MZ:derives G (ArithmeticOriginalStepProgram.model V R (Succ B) Z)) : derives G (fact U (Succ W) Scope [n;u]).
Proof.
 eapply (ArithmeticOriginalStepScope.preserve G B R V Z W U n t u).
 - unfold ArithmeticOriginalStepScopeSyntax.models;apply and_intro;[exact MR|apply and_intro;[exact MZ|apply and_intro;[exact MU|exact HC]]].
 - exact HS.
 - exact (ArithmeticNormalOriginal.same_carrier G N R (Succ B) T V Q Z n t u MN MQ MZ HF).
Defined.
Definition preserve G B R N T V Q W U n t u
 (MR:derives G (model B R (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V T (Succ N) Q))
 (MU:derives G (model W U (Succ W)))
 (HC:derives G (Le (ArithmeticOriginalStepScopeSyntax.limit B V) W))
 (HS:derives G (fact R (Succ B) Scope [n;t]))
 (HF:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;u]))
 : derives G (fact U (Succ W) Scope [n;u]).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite model_rename in PMR;cbn [rename_term map] in PMR.
 pose proof (renaming _ _ Datatypes.S MN) as PMN;rewrite ArithmeticNormalizedFacts.model_rename in PMN;cbn [rename_term map] in PMN.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite ArithmeticNormalStepProgram.model_rename in PMQ;cbn [rename_term map] in PMQ.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite model_rename in PMU;cbn [rename_term map] in PMU.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;cbn [rename_formula] in PHC;rewrite ArithmeticOriginalStepScopeSyntax.limit_rename in PHC;cbn [rename_term map] in PHC.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite fact_rename in PHS;cbn [rename_term map] in PHS.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite ArithmeticNormalStepProgram.fact_rename in PHF;cbn [rename_term map] in PHF.
 eapply ex_elim;[exact (ArithmeticOriginalStepProgram.exists_model G V R (Succ B))|].
 unfold shift_formula;rewrite fact_rename;cbn [rename_term map].
 eapply (with_original _ (shift_term B) (shift_term R) (shift_term N) (shift_term T) (shift_term V) (shift_term Q) (shift_term W) (shift_term U) (shift_term n) (shift_term t) (shift_term u) (Var 0));[apply under;exact PMR|apply under;exact PMN|apply under;exact PMQ|apply under;exact PMU|apply under;exact PHC|apply under;exact PHS|apply under;exact PHF|eapply and_right;apply here].
Defined.

End ArithmeticNormalStepScope.
