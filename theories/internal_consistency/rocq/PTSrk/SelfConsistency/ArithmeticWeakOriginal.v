(** Every accepted weak-head target yields a step in the independent original seven-constructor graph. Bounded source induction derives the bridge using the literal original Substitute relation. At the same carrier, the target query bound is derived and no additional capacity premise remains. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStepBridgeBounds ArithmeticWeakOriginalSyntax ArithmeticWeakOriginalSteps ArithmeticOriginalStepProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram.
Module ArithmeticWeakOriginal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticWeakOriginalSyntax.ArithmeticWeakOriginalSyntax.

Definition point_step G V R m T W U n t d u
 (HM:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (MO:derives G (ArithmeticOriginalStepProgram.model W R m U))
 (HP:derives G (before (property V T W U) t))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u]))
 (HB:derives G (Le (ArithmeticOriginalStepProgram.query n t u) W)) : derives G (ArithmeticOriginalStepProgram.fact W U n t u).
Proof.
 eapply ArithmeticNormalizedFacts.cases;[|exact HM|exact HF].
 split;[exact (ArithmeticWeakOriginalSteps.beta_branch G V R m T W U n t d u HM MO HB)|].
 split;[exact (ArithmeticWeakOriginalSteps.function_branch G V R m T W U n t d u HM MO HP HB)|exact tt].
Defined.
Definition at_step G V R m T W U t
 (HM:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (MO:derives G (ArithmeticOriginalStepProgram.model W R m U))
 (HP:derives G (before (property V T W U) t)) : derives G (at_code V T W U t).
Proof.
 pose proof (push 3 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 3 V G _ MO) as PO;unfold raise in PO;rewrite ArithmeticOriginalStepProgram.model_rename in PO.
 pose proof (push 3 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply (point_step _ (up 3 V) (up 3 R) (up 3 m) (up 3 T) (up 3 W) (up 3 U) (Var 2) (up 3 t) (Var 1) (Var 0));[relax PM|relax PO|relax PP|apply under,here|apply here].
Defined.
Definition all_steps G V R m T W U
 (HM:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (MO:derives G (ArithmeticOriginalStepProgram.model W R m U)) : derives G (All (property V T W U)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (renaming _ _ Datatypes.S MO) as PO;rewrite ArithmeticOriginalStepProgram.model_rename in PO.
 apply all_intro,imp_intro.
 eapply (at_step _ (shift_term V) (shift_term R) (shift_term m) (shift_term T) (shift_term W) (shift_term U) (Var 0));[apply under;exact PM|apply under;exact PO|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V T W U)) end;apply here.
Defined.
Definition translate G V R m T W U n t d u
 (HM:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (MO:derives G (ArithmeticOriginalStepProgram.model W R m U))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u]))
 (HB:derives G (Le (ArithmeticOriginalStepProgram.query n t u) W)) : derives G (ArithmeticOriginalStepProgram.fact W U n t u).
Proof. pose proof (all_elim G _ t (all_steps G V R m T W U HM MO)) as HA;rewrite property_inst in HA;exact (use_at G V T W U n t d u HA HF HB). Defined.
Definition same_carrier G V R m T U n t d u
 (HM:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (MO:derives G (ArithmeticOriginalStepProgram.model V R m U))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u])) : derives G (ArithmeticOriginalStepProgram.fact V U n t u).
Proof. eapply translate;[exact HM|exact MO|exact HF|exact (ArithmeticStepBridgeBounds.weak_bound G V T n t d u HF)]. Defined.

End ArithmeticWeakOriginal.
