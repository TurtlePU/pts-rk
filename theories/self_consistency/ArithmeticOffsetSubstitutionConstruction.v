(** Close the bounded offset successor by constructing all predecessor witnesses from original scopes. All carriers remain fixed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionCore ArithmeticOffsetSubstitutionWitnesses.
Module ArithmeticOffsetSubstitutionConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax.ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionCore.ArithmeticOffsetSubstitutionCore.
Definition zero_range G P j k u t s
 (HM:derives G (conditions P))
 (HO:derives G (fact (source_table P) (Succ (source_bound P)) Substitute [j;u;t;s])) : derives G (range P j k u t s Zero).
Proof.
 pose proof (push 3 (offset_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (push 3 (offset_bound P) G _ HO) as PHO;unfold raise in PHO;rewrite fact_rename in PHO;cbn [map rename_term] in PHO.

 unfold range;apply ArithmeticBoundedQuantifierBlocks.introduce;repeat apply imp_intro.
 eapply zero_value;[relax PHM|relax PHO|apply under,under,here|apply under,here|apply here]. Defined.
Definition successor_point G P n j k u t s d v1 h1 x1
 (HM:derives G (conditions P))
 (HJ:derives G (Le j k))
 (HK:derives G (Le k n))
 (HD:derives G (Le (Succ d) (source_bound P)))
 (SU:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;u]))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;t]))
 (SS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;s]))
 (HP:derives G (range P j k u t s d))
 (HV1:derives G (offset P k (Succ d) u v1))
 (HH1:derives G (offset P (Succ k) (Succ d) t h1))
 (HT1:derives G (offset P k (Succ d) s x1)) : derives G (output P j v1 h1 x1).
Proof.
 pose proof (push 3 (offset_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (push 3 (offset_bound P) G _ HJ) as PHJ;unfold raise in PHJ;cbn [map rename_term] in PHJ.
 pose proof (push 3 (offset_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [map rename_term] in PHK.
 pose proof (push 3 (offset_bound P) G _ HD) as PHD;unfold raise in PHD;cbn [map rename_term] in PHD.
 pose proof (push 3 (offset_bound P) G _ SU) as PSU;unfold raise in PSU;rewrite fact_rename in PSU;cbn [map rename_term] in PSU.
 pose proof (push 3 (offset_bound P) G _ ST) as PST;unfold raise in PST;rewrite fact_rename in PST;cbn [map rename_term] in PST.
 pose proof (push 3 (offset_bound P) G _ SS) as PSS;unfold raise in PSS;rewrite fact_rename in PSS;cbn [map rename_term] in PSS.
 pose proof (push 3 (offset_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite range_rename in PHP;cbn [map rename_term] in PHP.
 pose proof (push 3 (offset_bound P) G _ HV1) as PHV1;unfold raise in PHV1;rewrite offset_rename in PHV1;cbn [map rename_term] in PHV1.
 pose proof (push 3 (offset_bound P) G _ HH1) as PHH1;unfold raise in PHH1;rewrite offset_rename in PHH1;cbn [map rename_term] in PHH1.
 pose proof (push 3 (offset_bound P) G _ HT1) as PHT1;unfold raise in PHT1;rewrite offset_rename in PHT1;cbn [map rename_term] in PHT1.

 pose proof (ArithmeticOffsetSubstitutionWitnesses.construct G P n k d u t s HM (forget_successor G d (source_bound P) HD) HK SU ST SS) as HW.
 unfold ArithmeticOffsetSubstitutionWitnesses.package in HW.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HW].
 unfold raise;rewrite output_rename.
 eapply (advance _ (up_parameters 3 P) (up 3 n) (up 3 j) (up 3 k) (up 3 u) (up 3 t) (up 3 s) (up 3 d) (Var 2) (Var 1) (Var 0) (up 3 v1) (up 3 h1) (up 3 x1));
 [apply under;exact PHM|apply forget_successor;apply under;exact PHD|apply under;exact PHJ|apply under;exact PHK
 |apply under;exact PSU|apply under;exact PST| |eapply and_left;apply here|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here
 |apply under;exact PHV1|apply under;exact PHH1|apply under;exact PHT1].
 eapply use_range;[apply under;exact PHP|eapply and_left;apply here|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here]. Defined.
Definition successor_range G P n j k u t s d
 (HM:derives G (conditions P))
 (HJ:derives G (Le j k))
 (HK:derives G (Le k n))
 (HD:derives G (Le (Succ d) (source_bound P)))
 (SU:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;u]))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;t]))
 (SS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;s]))
 (HP:derives G (range P j k u t s d)) : derives G (range P j k u t s (Succ d)).
Proof.
 pose proof (push 3 (offset_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (push 3 (offset_bound P) G _ HJ) as PHJ;unfold raise in PHJ;cbn [map rename_term] in PHJ.
 pose proof (push 3 (offset_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [map rename_term] in PHK.
 pose proof (push 3 (offset_bound P) G _ HD) as PHD;unfold raise in PHD;cbn [map rename_term] in PHD.
 pose proof (push 3 (offset_bound P) G _ SU) as PSU;unfold raise in PSU;rewrite fact_rename in PSU;cbn [map rename_term] in PSU.
 pose proof (push 3 (offset_bound P) G _ ST) as PST;unfold raise in PST;rewrite fact_rename in PST;cbn [map rename_term] in PST.
 pose proof (push 3 (offset_bound P) G _ SS) as PSS;unfold raise in PSS;rewrite fact_rename in PSS;cbn [map rename_term] in PSS.
 pose proof (push 3 (offset_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite range_rename in PHP;cbn [map rename_term] in PHP.

 unfold range;apply ArithmeticBoundedQuantifierBlocks.introduce;repeat apply imp_intro.
 eapply successor_point;
 [relax PHM|relax PHJ|relax PHK|relax PHD|relax PSU|relax PST|relax PSS|relax PHP|apply under,under,here|apply under,here|apply here]. Defined.

End ArithmeticOffsetSubstitutionConstruction.
