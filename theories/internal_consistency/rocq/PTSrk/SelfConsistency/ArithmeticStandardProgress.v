(** Bounded EA progress of the actual least Standard graph towards an existing normal target. Exact identity/zero or one genuine normal step with count decremented by one follows from bounded target-code induction and all five literal source clauses. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardProgressSyntax ArithmeticStandardProgressSetup ArithmeticStandardProgressCases ArithmeticStandardProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram.
Module ArithmeticStandardProgress.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardProgressSyntax.ArithmeticStandardProgressSyntax ArithmeticStandardProgressSetup.ArithmeticStandardProgressSetup.

Definition point_step G B R m N H S K D Q u n t j
 (HM:derives G (models B R m N H S K D Q))
 (HP:derives G (before (property B N S D Q) u))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t j u))
 (HN:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;u])) : derives G (result B D Q n t j u).
Proof.
 eapply ArithmeticStandardProgram.cases;[|exact (old_standard G B R m N H S K D Q HM)|exact HF].
 split;[exact (ArithmeticStandardProgressCases.leaf_branch G false B R m N H S K D Q n t j u HM HF)|].
 split;[exact (ArithmeticStandardProgressCases.leaf_branch G true B R m N H S K D Q n t j u HM HF)|].
 split;[exact (ArithmeticStandardProgressCases.node_branch G PiNode B R m N H S K D Q n t j u HM HP HF HN)|].
 split;[exact (ArithmeticStandardProgressCases.node_branch G LamNode B R m N H S K D Q n t j u HM HP HF HN)|].
 split;[exact (ArithmeticStandardProgressCases.node_branch G AppNode B R m N H S K D Q n t j u HM HP HF HN)|exact tt].
Defined.
Definition at_step G B R m N H S K D Q u
 (HM:derives G (models B R m N H S K D Q))
 (HP:derives G (before (property B N S D Q) u)) : derives G (at_code B N S D Q u).
Proof.
 pose proof (push 3 B G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 3 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply (point_step _ (up 3 B) (up 3 R) (up 3 m) (up 3 N) (up 3 H) (up 3 S) (up 3 K) (up 3 D) (up 3 Q) (up 3 u) (Var 2) (Var 1) (Var 0));[relax PM|relax PP|apply under,here|apply here].
Defined.
Definition all_targets G B R m N H S K D Q
 (HM:derives G (models B R m N H S K D Q)) : derives G (All (property B N S D Q)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 apply all_intro,imp_intro.
 eapply (at_step _ (shift_term B) (shift_term R) (shift_term m) (shift_term N) (shift_term H) (shift_term S) (shift_term K) (shift_term D) (shift_term Q) (Var 0));[apply under;exact PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property B N S D Q)) end;apply here.
Defined.
Definition progress G B R m N H S K D Q n t j u
 (HM:derives G (models B R m N H S K D Q))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t j u))
 (HN:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;u])) : derives G (result B D Q n t j u).
Proof.
 pose proof (all_elim G _ u (all_targets G B R m N H S K D Q HM)) as HALL;rewrite property_inst in HALL.
 exact (use_at G B N S D Q u n t j HALL HF HN).
Defined.

End ArithmeticStandardProgress.
