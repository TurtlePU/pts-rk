(** Bounded EA counted Standard substitution: a reducing replacement of count l and a body reduction of count j yield an actual common Standard reduction of count at most j + nodes(body target)*l. The original target code induction preserves annotations and constructs every intermediate substitution; supporting model certificates remain explicit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax ArithmeticCountedStandardBounds ArithmeticCountedStandardSteps ArithmeticCountedReplacementOperations ArithmeticCountedReplacementSyntax ArithmeticStandardProgram.
Module ArithmeticCountedStandardSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedSubstitutionSetup.ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax.ArithmeticCountedStandardSyntax ArithmeticCountedStandardBounds.ArithmeticCountedStandardBounds ArithmeticCountedStandardSteps.ArithmeticCountedStandardSteps.

Definition point_step G P s n k u v l t j z a b (HM:derives G (conditions P))
 (HP:derives G (before (property P) s)) (HK:derives G (Le k n)) (HV:derives G (replacement P n u v l))
 (HS:derives G (scope P n s)) (HF:derives G (source P n t j s)) (HZ:derives G (size P s z))
 (HI:derives G (substituted P k u t a)) (HO:derives G (substituted P k v s b)) : derives G (result P n a b j z l).
Proof.
 pose proof (budget G P n u v l t j s z HM HV HF HZ) as BN.
 pose proof (source_index G P n t j s HF) as NI.
 eapply ArithmeticStandardProgram.cases;[|exact (source_standard G P HM)|exact HF].
 split;[exact (leaf_branch G false P n k u v l t j s z a b HM HK HV HS HZ HI HO BN NI)|].
 split;[exact (leaf_branch G true P n k u v l t j s z a b HM HK HV HS HZ HI HO BN NI)|].
 split;[exact (node_branch G PiNode P n k u v l t j s z a b HM HK HV HS HZ HI HO BN HP)|].
 split;[exact (node_branch G LamNode P n k u v l t j s z a b HM HK HV HS HZ HI HO BN HP)|].
 split;[exact (node_branch G AppNode P n k u v l t j s z a b HM HK HV HS HZ HI HO BN HP)|exact tt].
Defined.
Definition at_step G P s (HM:derives G (conditions P)) (HP:derives G (before (property P) s)) : derives G (at_code P s).
Proof.
 pose proof (push 10 (base P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 10 (base P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 7 apply imp_intro.
 eapply point_step;[relax PM|relax PP|apply under,under,under,under,under,under,here|apply under,under,under,under,under,here|
 apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_substitutions G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here.
Defined.
Definition transport G P n k u v l t j s z a b (HM:derives G (conditions P))
 (HK:derives G (Le k n)) (HV:derives G (replacement P n u v l))
 (HS:derives G (scope P n s)) (HF:derives G (source P n t j s)) (HZ:derives G (size P s z))
 (HI:derives G (substituted P k u t a)) (HO:derives G (substituted P k v s b)) : derives G (result P n a b j z l).
Proof.
 pose proof (all_elim G _ s (all_substitutions G P HM)) as D;rewrite property_inst in D.
 exact (use_at G P s n k u v l t j z a b D HK HV HS HF HZ HI HO).
Defined.
Definition original_transport G P n k u v l t j s z a b (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HU:derives G (ArithmeticCountedReplacementSyntax.base_scope P n u))
 (HV:derives G (ArithmeticCountedReplacementSyntax.base_scope P n v))
 (HR:derives G (ArithmeticCountedReplacementSyntax.base_standard P n u l v))
 (HS:derives G (scope P n s)) (HF:derives G (source P n t j s)) (HZ:derives G (size P s z))
 (HI:derives G (substituted P k u t a)) (HO:derives G (substituted P k v s b)) : derives G (result P n a b j z l).
Proof. exact (transport G P n k u v l t j s z a b HM HK (ArithmeticCountedReplacementOperations.original G P n u v l HM HU HV HR) HS HF HZ HI HO). Defined.

End ArithmeticCountedStandardSubstitution.
