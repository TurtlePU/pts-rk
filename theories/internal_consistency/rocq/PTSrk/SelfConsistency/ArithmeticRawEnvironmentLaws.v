(** Reuse the existing environment functionality theorems through proved agreement. The required hereditary model is constructed and immediately hidden, so no additional model premise escapes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticSharedEnvironmentAgreement ArithmeticHereditaryFacts ArithmeticEnvironmentLookupFunctionality ArithmeticEnvironmentShiftFunctionality.
Module ArithmeticRawEnvironmentLaws.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementProgram.ArithmeticRawReplacementProgram.
Definition get_unique G W R d T E i u v
 (HM:derives G (model W R d T (Succ W)))
 (HF:derives G (fact T (Succ W) Get [E;i;u]))
 (HK:derives G (fact T (Succ W) Get [E;i;v])) : derives G (Eq u v).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [map] in PF.
 pose proof (renaming _ _ Datatypes.S HK) as PK;rewrite fact_rename in PK;cbn [map] in PK.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G W R d (Succ W))|].
 unfold shift_formula;cbn [rename_formula].
 match goal with |-derives ?C _=>
 assert (HU:derives C (ArithmeticHereditaryFacts.model (shift_term W) (shift_term R) (shift_term d) (Var 0) (Succ (shift_term W)))) by (eapply and_right;apply here)
 end.
 eapply ArithmeticEnvironmentLookupFunctionality.lookup_unique;[exact HU| |].
 - eapply (ArithmeticSharedEnvironmentAgreement.get_preserved _ false true);[apply under;exact PM|exact HU|apply under;exact PF].
 - eapply (ArithmeticSharedEnvironmentAgreement.get_preserved _ false true);[apply under;exact PM|exact HU|apply under;exact PK].
Defined.
Definition shift_unique G B W R T E F H
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (model W R (Succ B) T (Succ W)))
 (HF:derives G (fact T (Succ W) Map [E;F]))
 (HK:derives G (fact T (Succ W) Map [E;H])) : derives G (Eq F H).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [map] in PF.
 pose proof (renaming _ _ Datatypes.S HK) as PK;rewrite fact_rename in PK;cbn [map] in PK.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G W R (Succ B) (Succ W))|].
 unfold shift_formula;cbn [rename_formula].
 match goal with |-derives ?C _=>
 assert (HU:derives C (ArithmeticHereditaryFacts.model (shift_term W) (shift_term R) (Succ (shift_term B)) (Var 0) (Succ (shift_term W)))) by (eapply and_right;apply here)
 end.
 eapply ArithmeticEnvironmentShiftFunctionality.shift_unique;[apply under;exact PR|exact HU| |].
 - eapply (ArithmeticSharedEnvironmentAgreement.map_preserved _ false true);[apply under;exact PM|exact HU|apply under;exact PF].
 - eapply (ArithmeticSharedEnvironmentAgreement.map_preserved _ false true);[apply under;exact PM|exact HU|apply under;exact PK].
Defined.

End ArithmeticRawEnvironmentLaws.
