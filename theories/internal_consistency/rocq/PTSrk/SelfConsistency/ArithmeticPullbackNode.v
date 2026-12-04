(** All six annotated child pullback cases, including arbitrary source head prefixes. A literal Standard view and the arithmetic zero/positive split connect the accepted positive branch to the complete zero-prefix reconstruction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPullbackSetup ArithmeticPullbackInput ArithmeticPullbackNodeInput ArithmeticPullbackInduction ArithmeticPullbackSyntax ArithmeticPullbackJoin ArithmeticPullbackPositive ArithmeticPullbackZeroNode ArithmeticStandardExtensionSetup ArithmeticStandardViews ArithmeticStandardProgram ArithmeticNormalStepProgram ArithmeticStandardCongruenceSyntax.
Module ArithmeticPullbackNode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPullbackSetup.ArithmeticPullbackSetup ArithmeticStandardCongruenceSyntax.ArithmeticStandardCongruenceSyntax.
Definition positive G q B R N H S f g K D Q U V L E h k X Y Z n t e x y v p a b h0 i j
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackInput.inputs B R S X (f 22) n t e (binary (tag q) x y) v p))
 (HV:derives G (ArithmeticStandardViews.point q B S B H n t e x y a b h0 i j))
 (HH:derives G (Le (Succ Zero) h0)) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (binary (tag q) x y) v p e).
Proof.
 eapply (ArithmeticPullbackPositive.node G q B R N H S f g K D Q U V L E h k X Y Z n t e v p x y a b h0 i j);
 [exact (small G B R N H S f g K D Q U V L E h k X Y Z HM)|exact (progress G B R N H S f g K D Q U V L E h k X Y Z HM)|exact (large G B R N H S f g K D Q U V L E h k X Y Z HM)|exact (input_step G B R N H S f g K D Q U V L E h k X Y Z HM)|exact (output_step G B R N H S f g K D Q U V L E h k X Y Z HM)|exact (original_step G B R N H S f g K D Q U V L E h k X Y Z HM)|exact (ArithmeticPullbackInput.scope G B R S X (f 22) n t e (binary (tag q) x y) v p HI)|exact (ArithmeticPullbackInput.step G B R S X (f 22) n t e (binary (tag q) x y) v p HI)|exact (ArithmeticPullbackInput.size G B R S X (f 22) n t e (binary (tag q) x y) v p HI)|exact (ArithmeticPullbackInput.source G B R S X (f 22) n t e (binary (tag q) x y) v p HI)|exact HV|exact HH].
Defined.
Definition with_view G q side B R N H S f g K D Q U V L E h k X Y Z n t e x y v p a b h0 i j
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HP:derives G (before (ArithmeticPullbackInduction.property B R S X (f 22) Y (k 6)) (binary (tag q) x y)))
 (HI:derives G (ArithmeticPullbackInput.inputs B R S X (f 22) n t e (binary (tag q) x y) (output q side x y v) p))
 (HS:derives G (ArithmeticNormalStepProgram.fact B X ArithmeticNormalStepProgram.Step [child_context q side n;child side x y;v]))
 (HG:derives G (ArithmeticPullbackJoin.guard q side B N X n x))
 (HV:derives G (ArithmeticStandardViews.point q B S B H n t e x y a b h0 i j)) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (binary (tag q) x y) (output q side x y v) p e).
Proof.
 eapply or_elim;[exact (discrete G Zero h0 (ArithmeticOrderDeductions.zero G h0))| |].
 - eapply (ArithmeticPullbackZeroNode.transport _ q side B R N H S f g K D Q U V L E h k X Y Z n t e x y v p a b h0 i j);[apply under;exact HM|apply under;exact HP| |apply under;exact HS|apply under;exact HG].
   unfold ArithmeticPullbackNodeInput.inputs;apply and_intro;[apply under;exact HI|apply and_intro;[apply under;exact HV|apply symmetry,here]].
 - eapply (positive _ q B R N H S f g K D Q U V L E h k X Y Z n t e x y (output q side x y v) p a b h0 i j);[apply under;exact HM|apply under;exact HI|apply under;exact HV|apply here].
Defined.
Definition transport G q side B R N H S f g K D Q U V L E h k X Y Z n t e x y v p
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HP:derives G (before (ArithmeticPullbackInduction.property B R S X (f 22) Y (k 6)) (binary (tag q) x y)))
 (HI:derives G (ArithmeticPullbackInput.inputs B R S X (f 22) n t e (binary (tag q) x y) (output q side x y v) p))
 (HS:derives G (ArithmeticNormalStepProgram.fact B X ArithmeticNormalStepProgram.Step [child_context q side n;child side x y;v]))
 (HG:derives G (ArithmeticPullbackJoin.guard q side B N X n x)) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (binary (tag q) x y) (output q side x y v) p e).
Proof.
 pose proof (small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 pose proof (ArithmeticStandardViews.node_view G q B S B H n t e x y (ArithmeticStandardExtensionSetup.standard G B R N H S f g MB) (ArithmeticPullbackInput.source G B R S X (f 22) n t e (binary (tag q) x y) (output q side x y v) p HI)) as HV.
 pose proof (push 5 B G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (push 5 B G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,ArithmeticPullbackInduction.property_rename,binary_rename in PHP;cbn [rename_term map] in PHP.
 pose proof (push 5 B G _ HI) as PHI;unfold raise in PHI;rewrite ArithmeticPullbackInput.inputs_rename,binary_rename,output_rename in PHI;cbn [rename_term map] in PHI.
 pose proof (push 5 B G _ HS) as PHS;unfold raise in PHS;rewrite ArithmeticNormalStepProgram.fact_rename in PHS;cbn [rename_term map] in PHS.
 pose proof (push 5 B G _ HG) as PHG;unfold raise in PHG;rewrite ArithmeticPullbackJoin.guard_rename in PHG;cbn [rename_term map] in PHG.
 rewrite child_context_rename,child_rename in PHS.
 unfold ArithmeticStandardViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite ArithmeticPullbackSyntax.result_rename,binary_rename,output_rename.
 eapply (with_view _ q side (up 5 B) (up 5 R) (up 5 N) (up 5 H) (up 5 S) (fun z=>up 5 (f z)) (fun z=>up 5 (g z)) (up 5 K) (up 5 D) (up 5 Q) (up 5 U) (up 5 V) (up 5 L) (up 5 E) (fun z=>up 5 (h z)) (fun z=>up 5 (k z)) (up 5 X) (up 5 Y) (up 5 Z) (up 5 n) (up 5 t) (up 5 e) (up 5 x) (up 5 y) (up 5 v) (up 5 p) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under;exact PHM|apply under;exact PHP|apply under;exact PHI|apply under;exact PHS|apply under;exact PHG|apply here].
Defined.

End ArithmeticPullbackNode.
