(** Export a certified history step into the current Standard chain, constructing its actual step graph internally. Reuse the proved one-step constructor and preserve all original source terms. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHistoryStandardSyntax ArithmeticHistoryStandardStep ArithmeticConstructedNormalStepInput ArithmeticStandardChainSyntax ArithmeticStandardChainTransport ArithmeticNormalStepProgram.
Module ArithmeticHistoryStandardExport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition with_step_model G M R0 N0 H0 S0 Q B R N H S n t j u v Z
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (HI:derives G (ArithmeticHistoryStandardSyntax.state B R N H S n t j u))
 (HB:derives G (Le M B))
 (HF:derives G (ArithmeticNormalStepProgram.fact M Q ArithmeticNormalStepProgram.Step [n;u;v]))
 (MZ:derives G (ArithmeticNormalStepProgram.model B N (Succ B) Z)) : derives G (ArithmeticHistoryStandardSyntax.package B n t v).
Proof.
 pose proof (ArithmeticHistoryStandardSyntax.models G B R N H S n t j u HI) as MN.
 assert (HC:derives G (ArithmeticStandardChainSyntax.covers B M M M M)) by (unfold ArithmeticStandardChainSyntax.covers;do 3 (apply and_intro;[exact HB|]);exact HB).
 eapply (ArithmeticHistoryStandardStep.construct G B R N H S Z n t j u v).
 unfold ArithmeticConstructedNormalStepInput.inputs.
 apply and_intro;[exact (ArithmeticStandardChainSyntax.original G B B B B R N H S MN)|].
 apply and_intro;[exact (ArithmeticStandardChainSyntax.normal G B B B B R N H S MN)|].
 apply and_intro;[exact (ArithmeticStandardChainSyntax.head G B B B B R N H S MN)|].
 apply and_intro;[exact (ArithmeticStandardChainSyntax.standard G B B B B R N H S MN)|].
 apply and_intro;[exact MZ|apply and_intro;[exact (ArithmeticHistoryStandardSyntax.scope G B R N H S n t j u HI)|apply and_intro]].
 - exact (ArithmeticStandardChainTransport.step_fact G M M M M R0 N0 H0 S0 B R N H S M Q Z ArithmeticNormalStepProgram.Step [n;u;v] HM MN HC HB MQ MZ HF).
 - exact (ArithmeticHistoryStandardSyntax.path G B R N H S n t j u HI).
Defined.
Definition construct G M R0 N0 H0 S0 Q B R N H S n t j u v
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (HI:derives G (ArithmeticHistoryStandardSyntax.state B R N H S n t j u))
 (HB:derives G (Le M B))
 (HF:derives G (ArithmeticNormalStepProgram.fact M Q ArithmeticNormalStepProgram.Step [n;u;v])) : derives G (ArithmeticHistoryStandardSyntax.package B n t v).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite ArithmeticStandardChainSyntax.common_rename in PHM;cbn [rename_formula rename_term map] in PHM.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite ArithmeticNormalStepProgram.model_rename in PMQ;cbn [rename_formula rename_term map] in PMQ.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite ArithmeticHistoryStandardSyntax.state_rename in PHI;cbn [rename_formula rename_term map] in PHI.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;cbn [rename_formula rename_term map] in PHB.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite ArithmeticNormalStepProgram.fact_rename in PHF;cbn [rename_formula rename_term map] in PHF.
 eapply ex_elim;[exact (ArithmeticNormalStepProgram.exists_model G B N (Succ B))|];unfold shift_formula;rewrite ArithmeticHistoryStandardSyntax.package_rename.
 eapply (with_step_model _ (shift_term M) (shift_term R0) (shift_term N0) (shift_term H0) (shift_term S0) (shift_term Q) (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term n) (shift_term t) (shift_term j) (shift_term u) (shift_term v) (Var 0));[apply under;exact PHM|apply under;exact PMQ|apply under;exact PHI|apply under;exact PHB|apply under;exact PHF|eapply and_right;apply here].
Defined.

End ArithmeticHistoryStandardExport.
