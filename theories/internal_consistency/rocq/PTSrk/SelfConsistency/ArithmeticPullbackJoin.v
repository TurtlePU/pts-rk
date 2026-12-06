(** Shared reconstruction for every annotated child position, including a source step in one child while the target changes in the other. All query bounds follow from the fixed envelope and exact quantitative budget. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases ArithmeticPullbackBounds ArithmeticPullbackSyntax ArithmeticPositivePullbackSyntax ArithmeticStandardExtensionSetup ArithmeticStandardExtensionBounds ArithmeticStandardExtensionModels ArithmeticStandardProgram ArithmeticStandardConstructors ArithmeticStandardBounds ArithmeticHeadPathProgram ArithmeticCountedModelBounds ArithmeticAfterStepCarrier ArithmeticAfterStepSyntax ArithmeticStandardExtensionBudget ArithmeticStandardBoundedPrefix ArithmeticNormalStepProgram ArithmeticNormalStepConstructors ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticStandardCongruenceSyntax.
Module ArithmeticPullbackJoin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .

Definition guard q (side:bool) C N Q n a:=if side then ArithmeticNormalStepProgram.left_guard q C Q a
 else ArithmeticNormalizedFacts.fact N (Succ C) (ArithmeticReadbackImageSyntax.normal_op (ArithmeticReadbackNodeCases.first_normal q)) [n;a].
Lemma guard_rename q side C N Q n a f : rename_formula f (guard q side C N Q n a)=guard q side (rename_term f C) (rename_term f N) (rename_term f Q) (rename_term f n) (rename_term f a).
Proof. destruct side,q;cbn [guard ArithmeticNormalStepProgram.left_guard];try rewrite ArithmeticNormalStepProgram.fact_rename;try rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma guard_subst q side C N Q n a f : subst_formula f (guard q side C N Q n a)=guard q side (subst_term f C) (subst_term f N) (subst_term f Q) (subst_term f n) (subst_term f a).
Proof. destruct side,q;cbn [guard ArithmeticNormalStepProgram.left_guard];try rewrite ArithmeticNormalStepProgram.fact_subst;unfold ArithmeticNormalizedFacts.fact;try rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition normal_lift G q side C N Q n a b s
 (HM:derives G (ArithmeticNormalStepProgram.model C N (Succ C) Q))
 (HS:derives G (ArithmeticNormalStepProgram.fact C Q ArithmeticNormalStepProgram.Step
 [ArithmeticStandardCongruenceSyntax.child_context q side n;ArithmeticStandardCongruenceSyntax.child side a b;s]))
 (HG:derives G (guard q side C N Q n a))
 (HB:derives G (Le (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step
 [n;binary (tag q) a b;ArithmeticStandardCongruenceSyntax.output q side a b s]) C)) :
 derives G (ArithmeticNormalStepProgram.fact C Q ArithmeticNormalStepProgram.Step
 [n;binary (tag q) a b;ArithmeticStandardCongruenceSyntax.output q side a b s]).
Proof. destruct side;[eapply ArithmeticNormalStepConstructors.left|eapply ArithmeticNormalStepConstructors.right];[exact HM|exact HS|exact HG|exact HB|exact HM|exact HS|exact HG|exact HB]. Defined.
Definition rebuild G q C R N H S f g n a b x y i j z e
 (HM:derives G (ArithmeticStandardExtensionSetup.models C R N H S f g))
 (HN:derives G (Le n C)) (HS:derives G (Le (binary (tag q) a b) C))
 (HT:derives G (Le (binary (tag q) x y) C))
 (HZ:derives G (Le z (ArithmeticCountedModelBounds.nodes C))) (HE:derives G (Le e C))
 (HC:derives G (Le (Add Zero (Add i j)) (ArithmeticStandardExtensionBudget.one_step z e)))
 (HA:derives G (ArithmeticStandardProgram.fact (ArithmeticStandardExtensionBounds.final_standard C) (g 6) n a i x))
 (HB:derives G (ArithmeticStandardProgram.fact (ArithmeticStandardExtensionBounds.final_standard C) (g 6) (next q n) b j y)) :
 derives G (ArithmeticStandardProgram.fact (ArithmeticStandardExtensionBounds.final_standard C) (g 6) n (binary (tag q) a b) (Add Zero (Add i j)) (binary (tag q) x y)).
Proof.
 pose proof (ArithmeticStandardExtensionSetup.extension G C R N H S f g HM) as MG.
 eapply (ArithmeticStandardConstructors.binary_intro _ _ _ _ _ q (match q with PiNode=>2|LamNode=>3|AppNode=>4 end));
 [destruct q;reflexivity|exact (ArithmeticStandardExtensionModels.model_at G C f g 6 ltac:(lia) MG)|exact HA|exact HB| |].
 - eapply ArithmeticHeadPathProgram.identity;[exact (ArithmeticStandardExtensionModels.model_at G C f g 5 ltac:(lia) MG)|].
   eapply (ArithmeticStandardBounds.head_bound G (ArithmeticStandardExtensionBounds.final_normal C));
   [apply ArithmeticStandardExtensionBounds.path_limit|eapply transitive;[exact HN|apply ArithmeticStandardExtensionBounds.source_normal]|eapply transitive;[exact HS|apply ArithmeticStandardExtensionBounds.source_normal]|apply ArithmeticOrderDeductions.zero|eapply transitive;[exact HS|apply ArithmeticStandardExtensionBounds.source_normal]].
 - exact (ArithmeticAfterStepCarrier.result_query G C n (binary (tag q) a b) (Add Zero (Add i j)) (binary (tag q) x y) z e HN HS HT HZ HE HC).
Defined.
Definition value G q side B R N H S f g Q n a b u x y s i j z e
 (HM:derives G (ArithmeticStandardExtensionSetup.models (ArithmeticPullbackBounds.limit B) R N H S f g))
 (MQ:derives G (ArithmeticNormalStepProgram.model (ArithmeticPullbackBounds.limit B) N (Succ (ArithmeticPullbackBounds.limit B)) Q))
 (HN:derives G (Le n B)) (HT:derives G (Le (binary (tag q) a b) B))
 (HU:derives G (Le u B)) (HV:derives G (Le (binary (tag q) x y) B))
 (HZ:derives G (Le z (ArithmeticCountedModelBounds.nodes (ArithmeticPullbackBounds.limit B)))) (HE:derives G (Le e B))
 (HC:derives G (Le (Add Zero (Add i j)) (ArithmeticStandardExtensionBudget.one_step z e)))
 (HO:derives G (ArithmeticPullbackBounds.output B n u (ArithmeticStandardCongruenceSyntax.output q side a b s)))
 (HS:derives G (ArithmeticNormalStepProgram.fact (ArithmeticPullbackBounds.limit B) Q ArithmeticNormalStepProgram.Step
 [ArithmeticStandardCongruenceSyntax.child_context q side n;ArithmeticStandardCongruenceSyntax.child side a b;s]))
 (HG:derives G (guard q side (ArithmeticPullbackBounds.limit B) N Q n a))
 (HA:derives G (ArithmeticStandardProgram.fact (ArithmeticStandardExtensionBounds.final_standard (ArithmeticPullbackBounds.limit B)) (g 6) n (if side then s else a) i x))
 (HB:derives G (ArithmeticStandardProgram.fact (ArithmeticStandardExtensionBounds.final_standard (ArithmeticPullbackBounds.limit B)) (g 6) (next q n) (if side then b else s) j y)) :
 derives G (ArithmeticPullbackSyntax.result B Q (g 6) n (binary (tag q) a b) u (binary (tag q) x y) z e).
Proof.
 assert (BS:derives G (Le (ArithmeticStandardCongruenceSyntax.output q side a b s) (ArithmeticPullbackBounds.limit B))) by
 (exact (ArithmeticPullbackBounds.result_cover G B n u _ HN HU HO)).
 eapply ArithmeticPullbackSyntax.introduce.
 unfold ArithmeticPullbackSyntax.point,ArithmeticPositivePullbackSyntax.point.
 apply and_intro;[exact HO|apply and_intro].
 - eapply normal_lift;[exact MQ|exact HS|exact HG|exact (ArithmeticPullbackBounds.step_bound G B n (binary (tag q) a b) u _ HN HT HU HO)].
 - unfold ArithmeticAfterStepSyntax.result;eapply ArithmeticStandardBoundedPrefix.introduce;[exact HC|].
   destruct side;eapply rebuild;[exact HM|eapply transitive;[exact HN|apply ArithmeticPullbackBounds.source_limit]|exact BS|eapply transitive;[exact HV|apply ArithmeticPullbackBounds.source_limit]|exact HZ|eapply transitive;[exact HE|apply ArithmeticPullbackBounds.source_limit]|exact HC|exact HA|exact HB|exact HM|eapply transitive;[exact HN|apply ArithmeticPullbackBounds.source_limit]|exact BS|eapply transitive;[exact HV|apply ArithmeticPullbackBounds.source_limit]|exact HZ|eapply transitive;[exact HE|apply ArithmeticPullbackBounds.source_limit]|exact HC|exact HA|exact HB].
Defined.

End ArithmeticPullbackJoin.
