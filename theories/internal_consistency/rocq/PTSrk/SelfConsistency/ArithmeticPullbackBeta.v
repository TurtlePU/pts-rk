(** Complete quantitative beta pullback from the original scoped target, Standard path, target normal step, original substitution and whole-redex node count. Both Standard views and all zero/positive prefix alternatives are discharged internally. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPullbackSetup ArithmeticPullbackInput ArithmeticPullbackNodeInput ArithmeticPullbackSyntax ArithmeticPullbackBetaZero ArithmeticPullbackBetaFront ArithmeticPullbackNode ArithmeticStandardExtensionSetup ArithmeticStandardViews ArithmeticBetaPrefix.
Module ArithmeticPullbackBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPullbackSetup.ArithmeticPullbackSetup.
Definition with_views G B R N H S f g K D Q U V L E h k X Y Z n t e A c v b p funterm arg h0 jf l ann body hf d i
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackNodeInput.inputs AppNode B R H S X (f 22) n t e (binary TLam A c) v b p funterm arg h0 jf l))
 (HS:derives G (fact R (Succ B) Substitute [Zero;v;c;b]))
 (HF:derives G (ArithmeticStandardViews.point LamNode B S B H n funterm jf A c ann body hf d i)) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (ArithmeticBetaPrefix.redex A c v) b p e).
Proof.
 eapply or_elim;[exact (discrete G Zero hf (ArithmeticOrderDeductions.zero G hf))| |].
 - eapply (ArithmeticPullbackBetaZero.transport _ B R N H S f g K D Q U V L E h k X Y Z n t e A c v b p funterm arg h0 jf l ann body hf d i);[apply under;exact HM|apply under;exact HI|apply under;exact HF|apply symmetry,here|apply under;exact HS].
 - eapply (ArithmeticPullbackBetaFront.transport _ B R N H S f g K D Q U V L E h k X Y Z n t e A c v b p funterm arg h0 jf l ann body hf d i);[apply under;exact HM|apply under;exact HI|apply under;exact HF|apply here].
Defined.
Definition zero_outer G B R N H S f g K D Q U V L E h k X Y Z n t e A c v b p funterm arg h0 jf l
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackNodeInput.inputs AppNode B R H S X (f 22) n t e (binary TLam A c) v b p funterm arg h0 jf l))
 (HS:derives G (fact R (Succ B) Substitute [Zero;v;c;b])) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (ArithmeticBetaPrefix.redex A c v) b p e).
Proof.
 pose proof (small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 pose proof (ArithmeticStandardViews.node_view G LamNode B S B H n funterm jf A c (ArithmeticStandardExtensionSetup.standard G B R N H S f g MB) (ArithmeticPullbackNodeInput.first G AppNode B R H S X (f 22) n t e (binary TLam A c) v b p funterm arg h0 jf l HI)) as HV.
 pose proof (push 5 B G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (push 5 B G _ HI) as PHI;unfold raise in PHI;rewrite ArithmeticPullbackNodeInput.inputs_rename,binary_rename in PHI;cbn [rename_term map] in PHI.
 pose proof (push 5 B G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [rename_term map] in PHS.

 unfold ArithmeticStandardViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite ArithmeticPullbackSyntax.result_rename,ArithmeticBetaPrefix.redex_rename.
 eapply (with_views _ (up 5 B) (up 5 R) (up 5 N) (up 5 H) (up 5 S) (fun z=>up 5 (f z)) (fun z=>up 5 (g z)) (up 5 K) (up 5 D) (up 5 Q) (up 5 U) (up 5 V) (up 5 L) (up 5 E) (fun z=>up 5 (h z)) (fun z=>up 5 (k z)) (up 5 X) (up 5 Y) (up 5 Z) (up 5 n) (up 5 t) (up 5 e) (up 5 A) (up 5 c) (up 5 v) (up 5 b) (up 5 p) (up 5 funterm) (up 5 arg) (up 5 h0) (up 5 jf) (up 5 l) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PHM|apply under;exact PHI|apply under;exact PHS|apply here].
Defined.
Definition with_outer G B R N H S f g K D Q U V L E h k X Y Z n t e A c v b p funterm arg h0 jf l
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackInput.inputs B R S X (f 22) n t e (ArithmeticBetaPrefix.redex A c v) b p))
 (HS:derives G (fact R (Succ B) Substitute [Zero;v;c;b]))
 (HO:derives G (ArithmeticStandardViews.point AppNode B S B H n t e (binary TLam A c) v funterm arg h0 jf l)) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (ArithmeticBetaPrefix.redex A c v) b p e).
Proof.
 eapply or_elim;[exact (discrete G Zero h0 (ArithmeticOrderDeductions.zero G h0))| |].
 - eapply (zero_outer _ B R N H S f g K D Q U V L E h k X Y Z n t e A c v b p funterm arg h0 jf l);[apply under;exact HM| |apply under;exact HS].
   unfold ArithmeticPullbackNodeInput.inputs;apply and_intro;[apply under;exact HI|apply and_intro;[apply under;exact HO|apply symmetry,here]].
 - eapply (ArithmeticPullbackNode.positive _ AppNode B R N H S f g K D Q U V L E h k X Y Z n t e (binary TLam A c) v b p funterm arg h0 jf l);[apply under;exact HM|apply under;exact HI|apply under;exact HO|apply here].
Defined.
Definition transport G B R N H S f g K D Q U V L E h k X Y Z n t e A c v b p
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackInput.inputs B R S X (f 22) n t e (ArithmeticBetaPrefix.redex A c v) b p))
 (HS:derives G (fact R (Succ B) Substitute [Zero;v;c;b])) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (ArithmeticBetaPrefix.redex A c v) b p e).
Proof.
 pose proof (small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 pose proof (ArithmeticStandardViews.node_view G AppNode B S B H n t e (binary TLam A c) v (ArithmeticStandardExtensionSetup.standard G B R N H S f g MB) (ArithmeticPullbackInput.source G B R S X (f 22) n t e (ArithmeticBetaPrefix.redex A c v) b p HI)) as HV.
 pose proof (push 5 B G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (push 5 B G _ HI) as PHI;unfold raise in PHI;rewrite ArithmeticPullbackInput.inputs_rename,ArithmeticBetaPrefix.redex_rename in PHI;cbn [rename_term map] in PHI.
 pose proof (push 5 B G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [rename_term map] in PHS.

 unfold ArithmeticStandardViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite ArithmeticPullbackSyntax.result_rename,ArithmeticBetaPrefix.redex_rename.
 eapply (with_outer _ (up 5 B) (up 5 R) (up 5 N) (up 5 H) (up 5 S) (fun z=>up 5 (f z)) (fun z=>up 5 (g z)) (up 5 K) (up 5 D) (up 5 Q) (up 5 U) (up 5 V) (up 5 L) (up 5 E) (fun z=>up 5 (h z)) (fun z=>up 5 (k z)) (up 5 X) (up 5 Y) (up 5 Z) (up 5 n) (up 5 t) (up 5 e) (up 5 A) (up 5 c) (up 5 v) (up 5 b) (up 5 p) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PHM|apply under;exact PHI|apply under;exact PHS|].
 unfold up;rewrite <-binary_rename;apply here.
Defined.

End ArithmeticPullbackBeta.
