(** Fixed original readback-shift setup and actual paired-environment/map models. The output environment carrier is an explicit tuple bound; no entry transport assumption is added. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticReadbackShiftSetup ArithmeticReadbackShift ArithmeticReadbackScopeSyntax ArithmeticEnvironmentReadbackProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticNormalizedProgram ArithmeticEnvironmentReadbackConstructors ArithmeticStructuralCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticUniformReadbackShift ArithmeticReadbackRecoveryBounds ArithmeticNormalizedFacts.
From PTSrk.SelfConsistency Require Import ArithmeticFixedEnvironmentReadbackSetup.
Module ArithmeticFixedEnvironmentReadbackBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Import ArithmeticFixedEnvironmentReadbackSetup.ArithmeticFixedEnvironmentReadbackSetup.
Definition original X D:=Add (ArithmeticReadbackRecoveryBounds.destination X D)
 (Add (invoke Natural [Zero;Zero]) (invoke Scope [X;fresh])).
Definition normal X D:=Add (ArithmeticReadbackRecoveryBounds.normal X D)
 (Add (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA [X;fresh;atom TVar;fresh])
 (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadN [X;fresh;certificate;fresh])).
Definition environment X D:=ArithmeticEnvironmentReadbackProgram.query X X X D.
Lemma original_rename X D f : rename_term f (original X D)=original (rename_term f X) (rename_term f D).
Proof. unfold original;cbn [rename_term];rewrite ArithmeticReadbackRecoveryBounds.destination_rename,!invoke_rename;reflexivity. Qed.
Lemma normal_rename X D f : rename_term f (normal X D)=normal (rename_term f X) (rename_term f D).
Proof. unfold normal,ArithmeticNormalizedProgram.query;cbn [rename_term];rewrite ArithmeticReadbackRecoveryBounds.normal_rename,!invoke_rename;reflexivity. Qed.
Lemma environment_rename X D f : rename_term f (environment X D)=environment (rename_term f X) (rename_term f D).
Proof. unfold environment;rewrite ArithmeticEnvironmentReadbackProgram.query_rename;reflexivity. Qed.
Definition ready G P
 (MO:derives G (model (base_bound P) (base_table P) (Succ (base_bound P))))
 (MN:derives G (ArithmeticNormalizedFacts.model (read_bound P) (base_table P) (Succ (base_bound P)) (read_table P) (Succ (read_bound P))))
 (ME:derives G (ArithmeticEnvironmentReadbackProgram.model (input_bound P) (read_table P) (Succ (read_bound P)) (input_table P) (Succ (input_bound P))))
 (MM:derives G (ArithmeticHereditaryFacts.model (map_bound P) (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))))
 (MT:derives G (model (target_bound P) (target_original P) (Succ (target_bound P))))
 (MR:derives G (ArithmeticNormalizedFacts.model (output_aux_bound P) (target_original P) (Succ (target_bound P)) (output_aux P) (Succ (output_aux_bound P))))
 (MF:derives G (ArithmeticEnvironmentReadbackProgram.model (output_bound P) (output_aux P) (Succ (output_aux_bound P)) (output_table P) (Succ (output_bound P))))
 (CO:derives G (Le (original (endpoint_bound P) (certificate_bound P)) (target_bound P)))
 (CN:derives G (Le (normal (endpoint_bound P) (certificate_bound P)) (output_aux_bound P)))
 (CE:derives G (Le (environment (endpoint_bound P) (certificate_bound P)) (output_bound P))) : derives G (conditions P).
Proof.
 apply and_intro;[exact MO|apply and_intro;[exact MN|apply and_intro;[exact ME|apply and_intro;[exact MM|]]]].
 apply and_intro;[exact MT|apply and_intro;[exact MR|apply and_intro;[exact MF|]]].
 apply and_intro;[eapply transitive;[apply extend_right|exact CO]|].
 apply and_intro;[eapply transitive;[apply extend_right|exact CN]|].
 apply and_intro;[exact CE|].
 apply and_intro.
 - eapply transitive;[|exact CO]. eapply transitive;[apply extend_right|apply extend_left].
 - apply and_intro.
   + eapply transitive;[|exact CO]. eapply transitive;apply extend_left.
   + apply and_intro.
     * eapply transitive;[|exact CN]. eapply transitive;[apply extend_right|apply extend_left].
     * apply and_intro;[|apply eq_reflexivity]. eapply transitive;[|exact CN]. eapply transitive;apply extend_left.
Defined.
End ArithmeticFixedEnvironmentReadbackBounds.
Print Assumptions ArithmeticFixedEnvironmentReadbackBounds.ready.
