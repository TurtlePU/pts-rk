(** Preserve scope through a genuine helper, then recover it in a fixed
    target model using the proved bound on the actual output query. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOriginalStepScope ArithmeticOriginalStepScopeSyntax ArithmeticOriginalStepProgram ArithmeticNormalOriginal ArithmeticNormalStepProgram ArithmeticNormalizedFacts.
From PTSrk.SelfConsistency Require Import ArithmeticNormalStepScope ArithmeticScopeModelRecovery ArithmeticOriginalModelExistence.
Module ArithmeticFixedNormalStepScope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition with_helper G B R N T V Q W U D n t u Z
 (MR:derives G (model B R (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V T (Succ N) Q))
 (MU:derives G (model W U (Succ W)))
 (HC:derives G (Le (ArithmeticScopeModelRecovery.capacity D) W))
 (HS:derives G (fact R (Succ B) Scope [n;t]))
 (HF:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;u]))
 (HB:derives G (Le (invoke Scope [n;u]) D))
 (MZ:derives G (model (ArithmeticOriginalStepScopeSyntax.limit B V) Z
 (Succ (ArithmeticOriginalStepScopeSyntax.limit B V)))) : derives G (fact U (Succ W) Scope [n;u]).
Proof.
 eapply (ArithmeticScopeModelRecovery.recover G (ArithmeticOriginalStepScopeSyntax.limit B V) Z W U D n u);
 [exact MZ|exact MU|exact HC| |exact HB].
 eapply ArithmeticNormalStepScope.preserve;
 [exact MR|exact MN|exact MQ|exact MZ|apply reflexive|exact HS|exact HF].
Defined.
Definition preserve G B R N T V Q W U D n t u
 (MR:derives G (model B R (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V T (Succ N) Q))
 (MU:derives G (model W U (Succ W)))
 (HC:derives G (Le (ArithmeticScopeModelRecovery.capacity D) W))
 (HS:derives G (fact R (Succ B) Scope [n;t]))
 (HF:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;u]))
 (HB:derives G (Le (invoke Scope [n;u]) D)) : derives G (fact U (Succ W) Scope [n;u]).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MN) as PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (renaming _ _ Datatypes.S MQ) as PQ;rewrite ArithmeticNormalStepProgram.model_rename in PQ.
 pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite model_rename in PU.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite ArithmeticScopeModelRecovery.capacity_rename in PC.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite ArithmeticNormalStepProgram.fact_rename in PF.
 pose proof (renaming _ _ Datatypes.S HB) as PB;cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [map rename_term] in PB.
 pose proof (ArithmeticOriginalModelExistence.exists_model G
 (ArithmeticOriginalStepScopeSyntax.limit B V) (Succ (ArithmeticOriginalStepScopeSyntax.limit B V))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;
 rewrite !ArithmeticOriginalStepScopeSyntax.limit_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 eapply (with_helper _ (shift_term B) (shift_term R) (shift_term N) (shift_term T) (shift_term V)
 (shift_term Q) (shift_term W) (shift_term U) (shift_term D) (shift_term n) (shift_term t) (shift_term u) (Var 0));
 [relax PR|relax PN|relax PQ|relax PU|relax PC|relax PS|relax PF|relax PB|eapply and_right;apply here].
Defined.
End ArithmeticFixedNormalStepScope.
Print Assumptions ArithmeticFixedNormalStepScope.preserve.
