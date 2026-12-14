(** Both child pullbacks from strong induction on the original target code. Exact child counts and scopes are extracted from genuine parent certificates; the successor-code decrease is derived for every annotated constructor. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPullbackSetup ArithmeticPullbackInput ArithmeticPullbackNodeInput ArithmeticPullbackInduction ArithmeticPullbackBounds ArithmeticPullbackSyntax ArithmeticPullbackJoin ArithmeticPullbackChild ArithmeticNormalStepProgram ArithmeticStandardExtensionSetup ArithmeticTermNodesProgram ArithmeticTermNodesViews ArithmeticCountedModelBounds ArithmeticCountedModelSyntax ArithmeticStandardCongruenceSyntax.
Module ArithmeticPullbackRecursive.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPullbackSetup.ArithmeticPullbackSetup ArithmeticStandardCongruenceSyntax.ArithmeticStandardCongruenceSyntax.
Definition with_counts G q side B R N H S f g K D Q U V L E h k X Y Z n t e x y v p a b h0 i j za zb
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HP:derives G (before (ArithmeticPullbackInduction.property B R S X (f 22) Y (k 6)) (binary (tag q) x y)))
 (HI:derives G (ArithmeticPullbackNodeInput.inputs q B R H S X (f 22) n t e x y (output q side x y v) p a b h0 i j))
 (HS:derives G (ArithmeticNormalStepProgram.fact B X ArithmeticNormalStepProgram.Step [child_context q side n;child side x y;v]))
 (HG:derives G (ArithmeticPullbackJoin.guard q side (ArithmeticPullbackBounds.limit B) V Y n a))
 (HC:derives G (ArithmeticTermNodesViews.point (ArithmeticCountedModelBounds.nodes B) (f 22) p x y za zb)) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (binary (tag q) x y) (output q side x y v) p e).
Proof.
 pose proof (small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 eapply (ArithmeticPullbackChild.transport G q side B R N H S f g K D Q U V L E h k X Y Z n t e x y v p a b h0 i j za zb);[exact HM|exact HI|eapply and_left;exact HC|exact HG|].
 eapply ArithmeticPullbackInduction.use_at.
 - eapply ArithmeticPullbackInduction.prior_value;[exact HP|destruct side;[apply first_bound|apply second_bound]].
 - unfold ArithmeticPullbackInput.inputs;apply and_intro.
   + exact (ArithmeticPullbackNodeInput.child_scope G q B R H S X (f 22) n t e x y (output q side x y v) p a b h0 i j side (ArithmeticStandardExtensionSetup.original G B R N H S f g MB) HI).
   + apply and_intro.
     * destruct side;[exact (ArithmeticPullbackNodeInput.first G q B R H S X (f 22) n t e x y (output q true x y v) p a b h0 i j HI)|exact (ArithmeticPullbackNodeInput.second G q B R H S X (f 22) n t e x y (output q false x y v) p a b h0 i j HI)].
     * apply and_intro;[exact HS|destruct side;[eapply and_left;eapply and_right|eapply and_right;eapply and_right];exact HC].
Defined.
Definition transport G q side B R N H S f g K D Q U V L E h k X Y Z n t e x y v p a b h0 i j
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HP:derives G (before (ArithmeticPullbackInduction.property B R S X (f 22) Y (k 6)) (binary (tag q) x y)))
 (HI:derives G (ArithmeticPullbackNodeInput.inputs q B R H S X (f 22) n t e x y (output q side x y v) p a b h0 i j))
 (HS:derives G (ArithmeticNormalStepProgram.fact B X ArithmeticNormalStepProgram.Step [child_context q side n;child side x y;v]))
 (HG:derives G (ArithmeticPullbackJoin.guard q side (ArithmeticPullbackBounds.limit B) V Y n a)) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (binary (tag q) x y) (output q side x y v) p e).
Proof.
 pose proof (small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 pose proof (ArithmeticPullbackNodeInput.root G q B R H S X (f 22) n t e x y (output q side x y v) p a b h0 i j HI) as HR.
 pose proof (ArithmeticPullbackInput.size G B R S X (f 22) n t e (binary (tag q) x y) (output q side x y v) p HR) as HZ.
 pose proof (ArithmeticTermNodesViews.node_view G q (ArithmeticCountedModelBounds.nodes B) (f 22) x y p (ArithmeticCountedModelSyntax.model_at G B f 22 ltac:(lia) (ArithmeticStandardExtensionSetup.counted G B R N H S f g MB)) HZ) as HV.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,ArithmeticPullbackInduction.property_rename,binary_rename in PHP;cbn [rename_term map] in PHP.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HI) as PHI;unfold raise in PHI;rewrite ArithmeticPullbackNodeInput.inputs_rename,output_rename in PHI;cbn [rename_term map] in PHI.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HS) as PHS;unfold raise in PHS;rewrite ArithmeticNormalStepProgram.fact_rename in PHS;cbn [rename_term map] in PHS.
 pose proof (push 2 (ArithmeticCountedModelBounds.nodes B) G _ HG) as PHG;unfold raise in PHG;rewrite ArithmeticPullbackJoin.guard_rename,ArithmeticPullbackBounds.limit_rename in PHG;cbn [rename_term map] in PHG.
 rewrite child_context_rename,child_rename in PHS.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite ArithmeticPullbackSyntax.result_rename,binary_rename,output_rename.
 eapply (with_counts _ q side (up 2 B) (up 2 R) (up 2 N) (up 2 H) (up 2 S) (fun z=>up 2 (f z)) (fun z=>up 2 (g z)) (up 2 K) (up 2 D) (up 2 Q) (up 2 U) (up 2 V) (up 2 L) (up 2 E) (fun z=>up 2 (h z)) (fun z=>up 2 (k z)) (up 2 X) (up 2 Y) (up 2 Z) (up 2 n) (up 2 t) (up 2 e) (up 2 x) (up 2 y) (up 2 v) (up 2 p) (up 2 a) (up 2 b) (up 2 h0) (up 2 i) (up 2 j) (Var 1) (Var 0));
 [apply under;exact PHM|apply under;exact PHP|apply under;exact PHI|apply under;exact PHS|apply under;exact PHG|].
 match goal with |-derives (?A::?GG) _=>pose proof (here GG A) as HH end.
 unfold up in HH |- *;rewrite ?ArithmeticCountedModelBounds.nodes_rename in HH |- *;exact HH.
Defined.

End ArithmeticPullbackRecursive.
