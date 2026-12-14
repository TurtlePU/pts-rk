(** Complete cross-child branch from actual first-child progress and a target second-child step. Both node counts, scopes and the bounded second-child continuation are constructed from the original certificates; all models stay fixed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPullbackSetup ArithmeticPullbackInput ArithmeticPullbackNodeInput ArithmeticPullbackBounds ArithmeticPullbackSyntax ArithmeticPullbackJoin ArithmeticPullbackCrossJoin ArithmeticPullbackAfter ArithmeticPullbackWitnesses ArithmeticStandardProgressSyntax ArithmeticStandardProgressBounds ArithmeticNormalStepProgram ArithmeticStandardExtensionSetup ArithmeticTermNodesProgram ArithmeticTermNodesViews ArithmeticCountedModelBounds ArithmeticCountedModelSyntax ArithmeticAfterStepSyntax ArithmeticStandardCongruenceSyntax.
Module ArithmeticPullbackCross.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPullbackSetup.ArithmeticPullbackSetup.
Definition with_point G q B R N H S f g K D Q U V L E h k X Y Z n t e x y v p a b h0 i j za zb s r
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackNodeInput.inputs q B R H S X (f 22) n t e x y (binary (tag q) x v) p a b h0 i j))
 (HS:derives G (ArithmeticNormalStepProgram.fact B X ArithmeticNormalStepProgram.Step [next q n;y;v]))
 (HG:derives G (ArithmeticPullbackJoin.guard q true (ArithmeticPullbackBounds.limit B) V Y n a))
 (HC:derives G (ArithmeticTermNodesViews.point (ArithmeticCountedModelBounds.nodes B) (f 22) p x y za zb))
 (HP:derives G (ArithmeticStandardProgressSyntax.step_point B D Q n a i x s r)) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (binary (tag q) x y) (binary (tag q) x v) p e).
Proof.
 pose proof (small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 pose proof (and_left _ _ _ HC) as HE.
 assert (HF:derives G (ArithmeticAfterStepSyntax.result (ArithmeticPullbackBounds.limit B) (k 6) (next q n) b v zb j)).
 { eapply (ArithmeticPullbackAfter.transport G B R N H S f g K D Q U V L E h k X Y Z (next q n) b j y v zb);[exact HM|].
   unfold ArithmeticPullbackInput.inputs;apply and_intro.
   - exact (ArithmeticPullbackNodeInput.child_scope G q B R H S X (f 22) n t e x y (binary (tag q) x v) p a b h0 i j false (ArithmeticStandardExtensionSetup.original G B R N H S f g MB) HI).
   - apply and_intro;[exact (ArithmeticPullbackNodeInput.second G q B R H S X (f 22) n t e x y (binary (tag q) x v) p a b h0 i j HI)|apply and_intro;[exact HS|eapply and_right;eapply and_right;exact HC]]. }
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite models_rename in PHM;cbn [rename_formula rename_term map] in PHM.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite ArithmeticPullbackNodeInput.inputs_rename,binary_rename in PHI;cbn [rename_formula rename_term map] in PHI.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;cbn [rename_formula rename_term map] in PHE.
 pose proof (renaming _ _ Datatypes.S HG) as PHG;rewrite ArithmeticPullbackJoin.guard_rename,ArithmeticPullbackBounds.limit_rename in PHG;cbn [rename_formula rename_term map] in PHG.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite ArithmeticStandardProgressSyntax.step_rename in PHP;cbn [rename_formula rename_term map] in PHP.
 rewrite ArithmeticPullbackWitnesses.continuation_expanded in HF;eapply ex_elim;[exact HF|].
 unfold shift_formula;rewrite ArithmeticPullbackSyntax.result_rename,!binary_rename.
 eapply (ArithmeticPullbackCrossJoin.value _ q (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (fun z=>shift_term (f z)) (fun z=>shift_term (g z)) (shift_term K) (shift_term D) (shift_term Q) (shift_term U) (shift_term V) (shift_term L) (shift_term E) (fun z=>shift_term (h z)) (fun z=>shift_term (k z)) (shift_term X) (shift_term Y) (shift_term Z) (shift_term n) (shift_term t) (shift_term e) (shift_term x) (shift_term y) (shift_term v) (shift_term p) (shift_term a) (shift_term b) (shift_term h0) (shift_term i) (shift_term j) (shift_term za) (shift_term zb) (shift_term s) (shift_term r) (Var 0));
 [apply under;exact PHM|apply under;exact PHI|apply under;exact PHE|apply under;exact PHG|apply under;exact PHP| |].
 - eapply and_left;apply here.
 - match goal with |-derives (?A::?GG) _=>pose proof (and_right _ _ _ (here GG A)) as HH end.
   unfold shift_term in HH |- *;rewrite ?next_rename in HH |- *;exact HH.
Defined.
Definition with_counts G q B R N H S f g K D Q U V L E h k X Y Z n t e x y v p a b h0 i j za zb
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackNodeInput.inputs q B R H S X (f 22) n t e x y (binary (tag q) x v) p a b h0 i j))
 (HS:derives G (ArithmeticNormalStepProgram.fact B X ArithmeticNormalStepProgram.Step [next q n;y;v]))
 (HG:derives G (ArithmeticPullbackJoin.guard q true (ArithmeticPullbackBounds.limit B) V Y n a))
 (HC:derives G (ArithmeticTermNodesViews.point (ArithmeticCountedModelBounds.nodes B) (f 22) p x y za zb))
 (HP:derives G (ArithmeticStandardProgressSyntax.positive B D Q n a i x)) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (binary (tag q) x y) (binary (tag q) x v) p e).
Proof.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM;cbn [rename_formula rename_term map] in PHM.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ HI) as PHI;unfold raise in PHI;rewrite ArithmeticPullbackNodeInput.inputs_rename,binary_rename in PHI;cbn [rename_formula rename_term map] in PHI.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ HS) as PHS;unfold raise in PHS;rewrite ArithmeticNormalStepProgram.fact_rename in PHS;cbn [rename_formula rename_term map] in PHS.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ HG) as PHG;unfold raise in PHG;rewrite ArithmeticPullbackJoin.guard_rename,ArithmeticPullbackBounds.limit_rename in PHG;cbn [rename_formula rename_term map] in PHG.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ HC) as PHC;unfold raise in PHC;rewrite ArithmeticTermNodesViews.point_rename,ArithmeticCountedModelBounds.nodes_rename in PHC;cbn [rename_formula rename_term map] in PHC.
 rewrite next_rename in PHS.
 unfold ArithmeticStandardProgressSyntax.positive in HP;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
 unfold raise;rewrite ArithmeticPullbackSyntax.result_rename,!binary_rename.
 eapply (with_point _ q (up 2 B) (up 2 R) (up 2 N) (up 2 H) (up 2 S) (fun z=>up 2 (f z)) (fun z=>up 2 (g z)) (up 2 K) (up 2 D) (up 2 Q) (up 2 U) (up 2 V) (up 2 L) (up 2 E) (fun z=>up 2 (h z)) (fun z=>up 2 (k z)) (up 2 X) (up 2 Y) (up 2 Z) (up 2 n) (up 2 t) (up 2 e) (up 2 x) (up 2 y) (up 2 v) (up 2 p) (up 2 a) (up 2 b) (up 2 h0) (up 2 i) (up 2 j) (up 2 za) (up 2 zb) (Var 1) (Var 0));
 [apply under;exact PHM|apply under;exact PHI|apply under;exact PHS|apply under;exact PHG|apply under;exact PHC|apply here].
Defined.
Definition transport G q B R N H S f g K D Q U V L E h k X Y Z n t e x y v p a b h0 i j
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackNodeInput.inputs q B R H S X (f 22) n t e x y (binary (tag q) x v) p a b h0 i j))
 (HS:derives G (ArithmeticNormalStepProgram.fact B X ArithmeticNormalStepProgram.Step [next q n;y;v]))
 (HG:derives G (ArithmeticPullbackJoin.guard q true (ArithmeticPullbackBounds.limit B) V Y n a))
 (HP:derives G (ArithmeticStandardProgressSyntax.positive B D Q n a i x)) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (binary (tag q) x y) (binary (tag q) x v) p e).
Proof.
 pose proof (small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 pose proof (ArithmeticPullbackNodeInput.root G q B R H S X (f 22) n t e x y (binary (tag q) x v) p a b h0 i j HI) as HR.
 pose proof (ArithmeticPullbackInput.size G B R S X (f 22) n t e (binary (tag q) x y) (binary (tag q) x v) p HR) as HZ.
 pose proof (ArithmeticTermNodesViews.node_view G q (ArithmeticCountedModelBounds.nodes B) (f 22) x y p (ArithmeticCountedModelSyntax.model_at G B f 22 ltac:(lia) (ArithmeticStandardExtensionSetup.counted G B R N H S f g MB)) HZ) as HV.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM;cbn [rename_formula rename_term map] in PHM.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HI) as PHI;unfold raise in PHI;rewrite ArithmeticPullbackNodeInput.inputs_rename,binary_rename in PHI;cbn [rename_formula rename_term map] in PHI.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HS) as PHS;unfold raise in PHS;rewrite ArithmeticNormalStepProgram.fact_rename in PHS;cbn [rename_formula rename_term map] in PHS.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HG) as PHG;unfold raise in PHG;rewrite ArithmeticPullbackJoin.guard_rename,ArithmeticPullbackBounds.limit_rename in PHG;cbn [rename_formula rename_term map] in PHG.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HP) as PHP;unfold raise in PHP;rewrite ArithmeticStandardProgressSyntax.positive_rename in PHP;cbn [rename_formula rename_term map] in PHP.
 rewrite next_rename in PHS.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite ArithmeticPullbackSyntax.result_rename,!binary_rename.
 eapply (with_counts _ q (up 2 B) (up 2 R) (up 2 N) (up 2 H) (up 2 S) (fun z=>up 2 (f z)) (fun z=>up 2 (g z)) (up 2 K) (up 2 D) (up 2 Q) (up 2 U) (up 2 V) (up 2 L) (up 2 E) (fun z=>up 2 (h z)) (fun z=>up 2 (k z)) (up 2 X) (up 2 Y) (up 2 Z) (up 2 n) (up 2 t) (up 2 e) (up 2 x) (up 2 y) (up 2 v) (up 2 p) (up 2 a) (up 2 b) (up 2 h0) (up 2 i) (up 2 j) (Var 1) (Var 0));
 [apply under;exact PHM|apply under;exact PHI|apply under;exact PHS|apply under;exact PHG| |apply under;exact PHP].
 unfold up;rewrite <-ArithmeticCountedModelBounds.nodes_rename;apply here.
Defined.

End ArithmeticPullbackCross.
