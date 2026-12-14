(** Transport both annotated Standard children and the head prefix, preserving the original count. The binder context is converted by an actual EA successor/addition equality. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax ArithmeticStandardOffsetCarrier ArithmeticOffsetShiftNodeView ArithmeticStandardConstructors ArithmeticStandardBounds ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticScopeViews ArithmeticScopeWeakeningSteps.
Module ArithmeticStandardOffsetNodeValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardOffsetSetup.ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax.ArithmeticStandardOffsetSyntax ArithmeticStandardOffsetCarrier.ArithmeticStandardOffsetCarrier.
Definition values G q P n k e t h a b i j x y u r v aa bb xx yy
 (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HD:derives G (Le e (src_bound P)))
 (H1:derives G (at_code P x)) (H2:derives G (at_code P y))
 (HS:derives G (scope P n (binary (tag q) x y)))
 (HP:derives G (ArithmeticHeadPathProgram.fact (old_path_bound P) (old_path_table P) n t h (binary (tag q) a b)))
 (HA:derives G (source P n a i x)) (HB:derives G (source P (next q n) b j y))
 (HI:derives G (shifted P k e t u)) (HJ:derives G (shifted P k e (binary (tag q) a b) r))
 (IP:derives G (ArithmeticOffsetShiftNodeView.point q (offset_table P) (Succ (offset_bound P)) k e a b r aa bb))
 (OP:derives G (ArithmeticOffsetShiftNodeView.point q (offset_table P) (Succ (offset_bound P)) k e x y v xx yy))
 (BC:derives G (Le (ArithmeticStandardProgram.query (Add n e) u (Add h (Add i j)) v) (new_standard_bound P))) :
 derives G (output P n e u (Add h (Add i j)) v).
Proof.
 pose proof (ArithmeticScopeViews.node_children G q (scope_bound P) (scope_table P) n x y (scope_model G P HM) HS) as C.
 eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply symmetry;eapply and_left;exact OP|].
 eapply (ArithmeticStandardConstructors.binary_intro _ _ _ _ _ q (match q with PiNode=>2|LamNode=>3|AppNode=>4 end));
 [destruct q;reflexivity|exact (target_standard G P HM)| | | |].
 - exact (use_at G P x n k e a i aa xx H1 HK HD (and_left _ _ _ C) HA (and_left _ _ _ (and_right _ _ _ IP)) (and_left _ _ _ (and_right _ _ _ OP))).
 - eapply ArithmeticStandardBounds.transport;[apply next_add|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|].
   exact (use_at G P y (next q n) (next q k) e b j bb yy H2 (ArithmeticScopeWeakeningSteps.next_monotone G q k n HK) HD
   (and_right _ _ _ C) HB (and_right _ _ _ (and_right _ _ _ IP)) (and_right _ _ _ (and_right _ _ _ OP))).
 - eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|eapply and_left;exact IP|].
   exact (head_transport G P n k e t h (binary (tag q) a b) u r HM HK HD HP (intermediate_scope G P q n t h a b i j x y HM HP HA HB HS) HI HJ).
 - eapply left_equality;[apply ArithmeticFactTransport.call_equal|exact BC].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_left;exact OP|exact tt]]]].
Defined.

End ArithmeticStandardOffsetNodeValues.
