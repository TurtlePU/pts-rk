(** Explicit elementary capacities for full readback recovery. Target
    original/normalized carriers depend only on endpoint and certificate bounds.
    Enlarging the source and its auxiliary count graph does not enter them. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHornProofs ArithmeticClauseAssignments ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticShapeModelRecovery ArithmeticSubstitutionModelRecovery
 ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetCodeSetup ArithmeticWeakTargetNodesSyntax
 ArithmeticTermNodesProgram ArithmeticSubstitutionCodeSetup ArithmeticReadbackRawReserve ArithmeticReadbackStepReserve
 ArithmeticRecoveredReadbackStep ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackFunctionSyntax ArithmeticTermNodesRecovery ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetModelRecovery ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoverySetup ArithmeticPairEnvelope
 ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticTermNodesBounds ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoverySyntax ArithmeticRawExponentBudget
 ArithmeticAdditionOrder ArithmeticReadbackCountReserve ArithmeticBoundedTermNodes.
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesBounds ArithmeticNumericEnvelopes
 ArithmeticNumericSlack ArithmeticShiftNodesSyntax ArithmeticReadbackRecoverySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoveryBounds ArithmeticReadbackModelRecovery.
Module ArithmeticReadbackRecoveryInitial.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.ArithmeticReadbackShapeSyntax.

Import ArithmeticStrongInduction.ArithmeticStrongInduction.
Import ArithmeticReadbackRecoverySetup.ArithmeticReadbackRecoverySetup
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Import ArithmeticReadbackRecoverySyntax.ArithmeticReadbackRecoverySyntax.
Import ArithmeticReadbackRecoveryBounds.ArithmeticReadbackRecoveryBounds.
Definition count_reserve G X D c (HC:derives G (Le c D)) : derives G
 (ArithmeticReadbackRawReserve.reserve (Succ Zero) X (Succ c) (nodes X D)).
Proof. apply ArithmeticReadbackRawReserve.monotone;[apply reflexive|apply successor_monotone;exact HC]. Defined.
Definition code_reserve G X D c (HC:derives G (Le c D)) : derives G
 (ArithmeticReadbackStepReserve.kept (slope X D) (exponent X D) (ArithmeticNumericEnvelopes.ambient X) (Succ c)).
Proof. apply ArithmeticReadbackRawReserve.monotone;[apply reflexive|apply successor_monotone;exact HC]. Defined.
Definition value_envelope G X t (HT:derives G (Le t X)) : derives G
 (envelope (ArithmeticNumericEnvelopes.ambient X) t).
Proof. eapply enlarge;[apply ArithmeticNumericEnvelopes.scale_monotone,successor_monotone;exact HT|apply ArithmeticNumericEnvelopes.value_envelope]. Defined.
Definition value_code G X D t (HT:derives G (Le t X)) : derives G (Le t (Exp (exponent X D))).
Proof. eapply ArithmeticRecoveredReadbackStep.output_code;apply and_intro;
 [exact (code_reserve G X D D (reflexive G D))|apply value_envelope;exact HT]. Defined.
Definition context_cover G X D n (HN:derives G (Le n X)) : derives G (Le n (depth X D)).
Proof. eapply transitive;[exact HN|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition context_reserve G X D n c (HN:derives G (Le n X)) (HC:derives G (Le c D)) : derives G (Le (Add n (Succ c)) (depth X D)).
Proof. apply ArithmeticAdditionOrder.monotone;[exact HN|apply successor_monotone;exact HC]. Defined.
Definition input_scope G B V X D S T H W U Z Q normal n t c v
 (HM:derives G (conditions (instance B V X D S T H W U Z Q)))
 (HF:derives G (read (instance B V X D S T H W U Z Q) normal n t c v))
 (HN:derives G (Le n X)) (HT:derives G (Le t X)) : derives G
 (fact S (Succ (source B X D)) Scope [n;t]).
Proof.
 destruct normal.
 - eapply (scope_endpoint G (instance B V X D S T H W U Z Q) ArithmeticReadbackScopeSyntax.NormalRead false n t c v);
   [exact HM|exact HF|apply context_cover;exact HN|apply value_code;exact HT].
 - eapply (scope_endpoint G (instance B V X D S T H W U Z Q) ArithmeticReadbackScopeSyntax.AtomicRead false n t c v);
   [exact HM|exact HF|apply context_cover;exact HN|apply value_code;exact HT].
Defined.
Definition initial G B V X D S T H W U Z Q normal n t c v s
 (HM:derives G (conditions (instance B V X D S T H W U Z Q)))
 (HF:derives G (read (instance B V X D S T H W U Z Q) normal n t c v))
 (HS:derives G (ArithmeticTermNodesProgram.fact (counts B V X D) H t s))
 (HN:derives G (Le n X)) (HT:derives G (Le t X)) (HC:derives G (Le c D))
 (HV:derives G (Le v X)) (BS:derives G (Le s t)) : derives G
 (data (instance B V X D S T H W U Z Q) normal c n t v s X (ArithmeticNumericEnvelopes.ambient X)).
Proof.
 apply and_intro;[exact HF|apply and_intro;[exact HS|]].
 apply and_intro;[eapply input_scope;[exact HM|exact HF|exact HN|exact HT]|].
 apply and_intro;[apply context_reserve;assumption|].
 apply and_intro.
 - eapply transitive;[exact BS|]. eapply transitive;[exact HT|apply forget_successor,ArithmeticExponentLaws.lower].
 - apply and_intro;[apply count_reserve;exact HC|].
   apply and_intro;[apply code_reserve;exact HC|].
   apply and_intro;[apply value_envelope;exact HT|].
   apply and_intro;[apply value_code;exact HV|exact HC].
Defined.
Definition recover G B V X D S T H W U Z Q normal n t c v s
 (HM:derives G (conditions (instance B V X D S T H W U Z Q)))
 (HF:derives G (read (instance B V X D S T H W U Z Q) normal n t c v))
 (HS:derives G (ArithmeticTermNodesProgram.fact (counts B V X D) H t s))
 (HN:derives G (Le n X)) (HT:derives G (Le t X)) (HC:derives G (Le c D))
 (HV:derives G (Le v X)) (BS:derives G (Le s t)) : derives G
 (result (instance B V X D S T H W U Z Q) normal n t c v).
Proof. eapply ArithmeticReadbackModelRecovery.recover;[exact HM|eapply initial;eassumption]. Defined.
End ArithmeticReadbackRecoveryInitial.
Print Assumptions ArithmeticReadbackRecoveryInitial.initial.
Print Assumptions ArithmeticReadbackRecoveryInitial.recover.
