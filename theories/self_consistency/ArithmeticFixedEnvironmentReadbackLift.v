(** Binder lifting of actual paired environment readbacks. Entry shifts preserve certificates; the fresh variable certificate is constructed by the original readback clauses. Its scope and numeric capacities remain explicit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticFixedEnvironmentReadbackSetup ArithmeticFixedEnvironmentReadbackSyntax ArithmeticFixedEnvironmentReadback ArithmeticEnvironmentReadbackProgram ArithmeticEnvironmentReadbackConstructors ArithmeticReadbackShiftSetup ArithmeticReadbackConstructors ArithmeticNormalizedProgram ArithmeticScopeConstructors ArithmeticNumericConstructors ArithmeticStructuralCallBounds.
Module ArithmeticFixedEnvironmentReadbackLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFixedEnvironmentReadbackSetup.ArithmeticFixedEnvironmentReadbackSetup ArithmeticFixedEnvironmentReadbackSyntax.ArithmeticFixedEnvironmentReadbackSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.

Definition fresh_scope_head G P n (HM:derives G (conditions P))
 (HN:derives G (Le (Succ n) (endpoint_bound P))) :
 derives G (Le (invoke Scope [Succ n;fresh]) (target_bound P)).
Proof.
 eapply transitive;[|exact (fresh_scope_capacity G P HM)].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HN|apply reflexive]].
Defined.
Definition fresh_scope G P n (HM:derives G (conditions P))
 (HN:derives G (Le (Succ n) (endpoint_bound P))) :
 derives G (fact (target_original P) (Succ (target_bound P)) Scope [Succ n;fresh]).
Proof.
 eapply (ArithmeticScopeConstructors.leaf G true (target_bound P) (target_original P) (Succ n) Zero Zero);
 [exact (target_original_model G P HM)| |apply successor_monotone,ArithmeticOrderDeductions.zero|exact (fresh_scope_head G P n HM HN)].
 exact (ArithmeticNumericConstructors.zero G (target_bound P) (target_original P)
 (target_original_model G P HM) (fresh_number_capacity G P HM)).
Defined.
Definition fresh_atomic_head G P n (HM:derives G (conditions P))
 (HN:derives G (Le (Succ n) (endpoint_bound P))) : derives G
 (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA [Succ n;fresh;atom TVar;fresh]) (output_aux_bound P)).
Proof.
 eapply transitive;[|exact (fresh_atomic_capacity G P HM)].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HN|apply reflexive]].
Defined.
Definition fresh_normal_head G P n (HM:derives G (conditions P))
 (HN:derives G (Le (Succ n) (endpoint_bound P))) : derives G
 (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadN [Succ n;fresh;certificate;fresh]) (output_aux_bound P)).
Proof.
 eapply transitive;[|exact (fresh_normal_capacity G P HM)].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HN|apply reflexive]].
Defined.
Definition fresh_readback G P n (HM:derives G (conditions P))
 (HN:derives G (Le (Succ n) (endpoint_bound P))) : derives G (output_read P (Succ n) fresh certificate fresh).
Proof.
 pose proof (target_read_model G P HM) as MT.
 eapply ArithmeticReadbackConstructors.atomic;[exact MT| |exact (fresh_normal_head G P n HM HN)].
 exact (ArithmeticReadbackConstructors.leaf G true _ _ _ _ (Succ n) Zero MT
 (fresh_scope G P n HM HN) (fresh_atomic_head G P n HM HN)).
Defined.
Definition lift_reads G P E n F b a v
 (HM:derives G (conditions P)) (HE:derives G (source_reads P n E F b))
 (HA:derives G (mapped P E a)) (HV:derives G (mapped P F v))
 (BC:derives G (Le certificate b)) (HO:derives G (post P n b (lifted a) (lifted v))) :
 derives G (output_reads P (Succ n) (lifted a) (lifted v) b).
Proof.
 eapply ArithmeticEnvironmentReadbackConstructors.extension;
 [exact (output_model G P HM)| | |exact BC|exact (head_bound G P n b (lifted a) (lifted v) HM HO)].
 - eapply ArithmeticFixedEnvironmentReadback.shift_reads;[exact HM|exact HE|exact HA|exact HV|].
   exact (post_tails G P n b (lifted a) (lifted v) a fresh v fresh HO (eq_reflexivity _ _) (eq_reflexivity _ _)).
 - exact (fresh_readback G P n HM (post_context G P n b (lifted a) (lifted v) HO)).
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 22 (Imp (conditions (FixedEnvironmentReadbackParameters (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6))) (Imp (source_reads (FixedEnvironmentReadbackParameters (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6)) (Var 4) (Var 5) (Var 3) (Var 2)) (Imp (mapped (FixedEnvironmentReadbackParameters (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6)) (Var 5) (Var 1)) (Imp (mapped (FixedEnvironmentReadbackParameters (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6)) (Var 3) (Var 0)) (Imp (Le certificate (Var 2)) (Imp (post (FixedEnvironmentReadbackParameters (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6)) (Var 4) (Var 2) (lifted (Var 1)) (lifted (Var 0))) (output_reads (FixedEnvironmentReadbackParameters (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6)) (Succ (Var 4)) (lifted (Var 1)) (lifted (Var 0)) (Var 2)))))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 22 apply all_intro;do 6 apply imp_intro.
 eapply (lift_reads _ (FixedEnvironmentReadbackParameters (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6)) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));repeat first [apply here|apply under]. Defined.
End ArithmeticFixedEnvironmentReadbackLift.
Print Assumptions ArithmeticFixedEnvironmentReadbackLift.universal.
Print Assumptions ArithmeticFixedEnvironmentReadbackLift.fresh_readback.
Print Assumptions ArithmeticFixedEnvironmentReadbackLift.lift_reads.
