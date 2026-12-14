(** Closed EA cancellation for the ORIGINAL Shift and Substitute graphs. No scope, totality or extra model premise is used; the cross-model form constructs its common model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticShiftCancellationSyntax ArithmeticShiftCancellationLeaves ArithmeticShiftCancellationNodes ArithmeticHornCases ArithmeticOriginalModelExistence ArithmeticModelCarrier.
Module ArithmeticShiftCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticShiftCancellationSyntax.ArithmeticShiftCancellationSyntax ArithmeticShiftCancellationLeaves.ArithmeticShiftCancellationLeaves ArithmeticShiftCancellationNodes.ArithmeticShiftCancellationNodes ArithmeticHornCases.ArithmeticHornCases.
Definition point_step G W T t k w h u (HM:derives G (model W T (Succ W))) (HP:derives G (before (property W T) t))
 (HF:derives G (fact T (Succ W) Shift [k;t;h])) (HU:derives G (fact T (Succ W) Substitute [k;w;h;u])) : derives G (Eq u t).
Proof.
 eapply checker;[|exact HM|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [shift_sort;shift_below;shift_above;clause PiNode;clause LamNode;clause AppNode] G W T (Succ W) (invoke Shift [k;t;h]) (Eq u t)).
 split;[exact (sort_step G W T k w t h u HM HU)|].
 split;[exact (below_step G W T k w t h u HM HU)|].
 split;[exact (above_step G W T k w t h u HM HU)|].
 split;[exact (node_step G PiNode W T k w t h u HM HP HU)|].
 split;[exact (node_step G LamNode W T k w t h u HM HP HU)|].
 split;[exact (node_step G AppNode W T k w t h u HM HP HU)|exact tt]. Defined.
Definition at_step G W T t (HM:derives G (model W T (Succ W))) (HP:derives G (before (property W T) t)) : derives G (at_code W T t).
Proof.
 pose proof (push 4 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 4 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply point_step;[relax PM|relax PP|apply under,here|apply here]. Defined.
Definition all_cancel G W T (HM:derives G (model W T (Succ W))) : derives G (All (property W T)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T)) end;apply here. Defined.
Definition cancel G W T k w t h u (HM:derives G (model W T (Succ W)))
 (HF:derives G (fact T (Succ W) Shift [k;t;h])) (HU:derives G (fact T (Succ W) Substitute [k;w;h;u])) : derives G (Eq u t).
Proof. pose proof (all_elim G _ t (all_cancel G W T HM)) as H;rewrite property_inst in H;exact (use_at G W T t k w h u H HF HU). Defined.
Definition cross_model G B R W T k w t h u (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HF:derives G (fact R (Succ B) Shift [k;t;h])) (HU:derives G (fact T (Succ W) Substitute [k;w;h;u])) : derives G (Eq u t).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [map] in PF.
 pose proof (renaming _ _ Datatypes.S HU) as PU;rewrite fact_rename in PU;cbn [map] in PU.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (Add B W) (Succ (Add B W)))|].
 eapply cancel;[eapply and_right;apply here| |].
 - eapply ArithmeticModelCarrier.original_fact;[apply extend_right|relax PR|eapply and_right;apply here|relax PF].
 - eapply ArithmeticModelCarrier.original_fact;[apply extend_left|relax PT|eapply and_right;apply here|relax PU]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 7
 (Imp (model (Var 6) (Var 5) (Succ (Var 6)))
 (Imp (fact (Var 5) (Succ (Var 6)) Shift [Var 4;Var 2;Var 1])
 (Imp (fact (Var 5) (Succ (Var 6)) Substitute [Var 4;Var 3;Var 1;Var 0]) (Eq (Var 0) (Var 2))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 7 apply all_intro;do 3 apply imp_intro;eapply cancel;[apply under,under,here|apply under,here|apply here]. Defined.

End ArithmeticShiftCancellation.
