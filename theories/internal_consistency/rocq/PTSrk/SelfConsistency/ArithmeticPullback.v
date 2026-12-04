(** Full quantitative pullback in bounded EA with fixed genuine models. Target-code induction covers every literal normal-step clause and preserves the original structural node count: one source normal step followed by a Standard path of count at most one plus target nodes times the old count. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPullbackSetup ArithmeticPullbackInput ArithmeticPullbackInduction ArithmeticPullbackSyntax ArithmeticPullbackCases ArithmeticNormalStepProgram.
Module ArithmeticPullback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPullbackSetup.ArithmeticPullbackSetup ArithmeticPullbackInduction.ArithmeticPullbackInduction.
Definition point_step G B R N H S f g K D Q U V L E h k X Y Z n t j u v z
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HP:derives G (before (property B R S X (f 22) Y (k 6)) u))
 (HI:derives G (ArithmeticPullbackInput.inputs B R S X (f 22) n t j u v z)) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t u v z j).
Proof.
 eapply ArithmeticNormalStepProgram.cases;[|exact (input_step G B R N H S f g K D Q U V L E h k X Y Z HM)|exact (ArithmeticPullbackInput.step G B R S X (f 22) n t j u v z HI)].
 split;[exact (ArithmeticPullbackCases.weak_branch G B R N H S f g K D Q U V L E h k X Y Z n t j u v z HM HP HI)|].
 split;[exact (ArithmeticPullbackCases.node_branch G PiNode true B R N H S f g K D Q U V L E h k X Y Z n t j u v z HM HP HI)|].
 split;[exact (ArithmeticPullbackCases.node_branch G PiNode false B R N H S f g K D Q U V L E h k X Y Z n t j u v z HM HP HI)|].
 split;[exact (ArithmeticPullbackCases.node_branch G LamNode true B R N H S f g K D Q U V L E h k X Y Z n t j u v z HM HP HI)|].
 split;[exact (ArithmeticPullbackCases.node_branch G LamNode false B R N H S f g K D Q U V L E h k X Y Z n t j u v z HM HP HI)|].
 split;[exact (ArithmeticPullbackCases.node_branch G AppNode true B R N H S f g K D Q U V L E h k X Y Z n t j u v z HM HP HI)|].
 split;[exact (ArithmeticPullbackCases.node_branch G AppNode false B R N H S f g K D Q U V L E h k X Y Z n t j u v z HM HP HI)|exact tt].
Defined.
Definition at_step G B R N H S f g K D Q U V L E h k X Y Z u
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HP:derives G (before (property B R S X (f 22) Y (k 6)) u)) : derives G (at_code B R S X (f 22) Y (k 6) u).
Proof.
 pose proof (push 5 (base B) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM.
 pose proof (push 5 (base B) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply (point_step _ (up 5 B) (up 5 R) (up 5 N) (up 5 H) (up 5 S) (fun z=>up 5 (f z)) (fun z=>up 5 (g z)) (up 5 K) (up 5 D) (up 5 Q) (up 5 U) (up 5 V) (up 5 L) (up 5 E) (fun z=>up 5 (h z)) (fun z=>up 5 (k z)) (up 5 X) (up 5 Y) (up 5 Z) (Var 4) (Var 3) (Var 2) (up 5 u) (Var 1) (Var 0));[refine (weaken _ _ _ _ PHM);intros F0 HF0;cbn [map In] in *;tauto|refine (weaken _ _ _ _ PHP);intros F0 HF0;cbn [map In] in *;tauto|apply here].
Defined.
Definition all_targets G B R N H S f g K D Q U V L E h k X Y Z (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z)) : derives G (All (property B R S X (f 22) Y (k 6))).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite models_rename in PHM.
 apply all_intro,imp_intro.
 eapply (at_step _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (fun z=>shift_term (f z)) (fun z=>shift_term (g z)) (shift_term K) (shift_term D) (shift_term Q) (shift_term U) (shift_term V) (shift_term L) (shift_term E) (fun z=>shift_term (h z)) (fun z=>shift_term (k z)) (shift_term X) (shift_term Y) (shift_term Z) (Var 0));[apply under;exact PHM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property B R S X (f 22) Y (k 6))) end;apply here.
Defined.
Definition transport G B R N H S f g K D Q U V L E h k X Y Z n t j u v z
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackInput.inputs B R S X (f 22) n t j u v z)) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t u v z j).
Proof.
 pose proof (all_elim G _ u (all_targets G B R N H S f g K D Q U V L E h k X Y Z HM)) as HA;rewrite property_inst in HA.
 exact (use_at G B R S X (f 22) Y (k 6) u n t j v z HA HI).
Defined.

End ArithmeticPullback.
