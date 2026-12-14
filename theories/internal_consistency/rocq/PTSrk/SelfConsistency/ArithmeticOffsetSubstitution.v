(** Actual bounded EA induction proves original insertion/substitution transport at every bounded offset, reusing one-insertion transport and proved fixed-model compaction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionConstruction.
Module ArithmeticOffsetSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax.ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionConstruction.ArithmeticOffsetSubstitutionConstruction.
Definition all_offsets G P n j k u t s
 (HM:derives G (conditions P))
 (HJ:derives G (Le j k))
 (HK:derives G (Le k n))
 (SU:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;u]))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;t]))
 (SS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;s]))
 (HO:derives G (fact (source_table P) (Succ (source_bound P)) Substitute [j;u;t;s])) : derives G (All (property P j k u t s)).
Proof.

 apply induct;[apply at_bounded|rewrite property_inst;apply imp_intro;eapply zero_range;[relax HM|relax HO]|].
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S HJ) as PHJ;cbn [map rename_term] in PHJ.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [map rename_term] in PHK.
 pose proof (renaming _ _ Datatypes.S SU) as PSU;rewrite fact_rename in PSU;cbn [map rename_term] in PSU.
 pose proof (renaming _ _ Datatypes.S ST) as PST;rewrite fact_rename in PST;cbn [map rename_term] in PST.
 pose proof (renaming _ _ Datatypes.S SS) as PSS;rewrite fact_rename in PSS;cbn [map rename_term] in PSS.

 apply all_intro,imp_intro;rewrite property_next;apply imp_intro.
 eapply successor_range;[relax PHM|relax PHJ|relax PHK|apply here|relax PSU|relax PST|relax PSS|].
 eapply imp_elim;[apply under,here|apply forget_successor,here]. Defined.
Definition substitute_transport G P n j k u t s d v h x
 (HM:derives G (conditions P))
 (HJ:derives G (Le j k))
 (HK:derives G (Le k n))
 (SU:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;u]))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;t]))
 (SS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;s]))
 (HO:derives G (fact (source_table P) (Succ (source_bound P)) Substitute [j;u;t;s]))
 (HD:derives G (Le d (source_bound P)))
 (HV:derives G (offset P k d u v))
 (HH:derives G (offset P (Succ k) d t h))
 (HT:derives G (offset P k d s x)) : derives G (output P j v h x).
Proof.

 pose proof (all_elim G _ d (all_offsets G P n j k u t s HM HJ HK SU ST SS HO)) as H;rewrite property_inst in H.
 exact (use_range G P j k u t s d v h x (imp_elim _ _ _ H HD) HV HH HT). Defined.

End ArithmeticOffsetSubstitution.
