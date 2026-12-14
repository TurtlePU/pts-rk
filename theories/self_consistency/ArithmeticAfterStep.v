(** Bounded EA standardization of every accepted original seven-constructor annotated step. One course-of-values induction on the source code keeps all models fixed and proves a Standard path bounded by one plus source_nodes times the original count. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticAfterStepSyntax ArithmeticAfterStepCases ArithmeticOriginalStepProgram ArithmeticStandardExtensionSetup ArithmeticCountedModelBounds ArithmeticStandardProgram ArithmeticTermNodesProgram.
Module ArithmeticAfterStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedModelBounds.ArithmeticCountedModelBounds ArithmeticStandardExtensionSetup.ArithmeticStandardExtensionSetup ArithmeticAfterStepSyntax.ArithmeticAfterStepSyntax.

Definition point_step G B R N H S f g Q s n start j u z
 (HM:derives G (models B R N H S f g)) (MQ:derives G (ArithmeticOriginalStepProgram.model B R (Succ B) Q))
 (HP:derives G (before (property B R S Q (f 22) (g 6)) s))
 (HS:derives G (fact R (Succ B) Scope [n;s])) (HQ:derives G (ArithmeticOriginalStepProgram.fact B Q n s u))
 (HF:derives G (ArithmeticStandardProgram.fact B S n start j s)) (HZ:derives G (ArithmeticTermNodesProgram.fact (nodes B) (f 22) s z)) :
 derives G (result B (g 6) n start u z j).
Proof.
 assert (BU:derives G (Le u B)) by (apply reflects;exact (field_bound G Q (Succ B) Context [n;s;u] 2 HQ)).
 eapply ArithmeticOriginalStepProgram.cases;[|exact MQ|exact HQ].
 split;[exact (ArithmeticAfterStepCases.beta_branch G B R N H S f g Q n start j s u z HM HS HF HZ)|].
 split;[exact (ArithmeticAfterStepCases.node_branch G PiNode true B R N H S f g Q n start j s u z HM HP HS HF HZ BU)|].
 split;[exact (ArithmeticAfterStepCases.node_branch G PiNode false B R N H S f g Q n start j s u z HM HP HS HF HZ BU)|].
 split;[exact (ArithmeticAfterStepCases.node_branch G LamNode true B R N H S f g Q n start j s u z HM HP HS HF HZ BU)|].
 split;[exact (ArithmeticAfterStepCases.node_branch G LamNode false B R N H S f g Q n start j s u z HM HP HS HF HZ BU)|].
 split;[exact (ArithmeticAfterStepCases.node_branch G AppNode true B R N H S f g Q n start j s u z HM HP HS HF HZ BU)|].
 split;[exact (ArithmeticAfterStepCases.node_branch G AppNode false B R N H S f g Q n start j s u z HM HP HS HF HZ BU)|exact tt].
Defined.
Definition at_step G B R N H S f g Q s
 (HM:derives G (models B R N H S f g)) (MQ:derives G (ArithmeticOriginalStepProgram.model B R (Succ B) Q))
 (HP:derives G (before (property B R S Q (f 22) (g 6)) s)) : derives G (at_code B R S Q (f 22) (g 6) s).
Proof.
 pose proof (push 5 (base B) G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 5 (base B) G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticOriginalStepProgram.model_rename in PQ;cbn [rename_term] in PQ.
 pose proof (push 5 (base B) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 4 apply imp_intro.
 eapply (point_step _ (up 5 B) (up 5 R) (up 5 N) (up 5 H) (up 5 S) (fun k=>up 5 (f k)) (fun k=>up 5 (g k)) (up 5 Q) (up 5 s) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[relax PM|relax PQ|relax PP|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_steps G B R N H S f g Q
 (HM:derives G (models B R N H S f g)) (MQ:derives G (ArithmeticOriginalStepProgram.model B R (Succ B) Q)) :
 derives G (All (property B R S Q (f 22) (g 6))).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 pose proof (renaming _ _ Datatypes.S MQ) as PQ;rewrite ArithmeticOriginalStepProgram.model_rename in PQ;cbn [rename_term] in PQ.
 apply all_intro,imp_intro.
 eapply (at_step _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (fun k=>shift_term (f k)) (fun k=>shift_term (g k)) (shift_term Q) (Var 0));[apply under;exact PM|apply under;exact PQ|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property B R S Q (f 22) (g 6))) end;apply here.
Defined.
Definition transport G B R N H S f g Q s n start j u z
 (HM:derives G (models B R N H S f g)) (MQ:derives G (ArithmeticOriginalStepProgram.model B R (Succ B) Q))
 (HS:derives G (fact R (Succ B) Scope [n;s])) (HQ:derives G (ArithmeticOriginalStepProgram.fact B Q n s u))
 (HF:derives G (ArithmeticStandardProgram.fact B S n start j s)) (HZ:derives G (ArithmeticTermNodesProgram.fact (nodes B) (f 22) s z)) :
 derives G (result B (g 6) n start u z j).
Proof. pose proof (all_elim G _ s (all_steps G B R N H S f g Q HM MQ)) as D;rewrite property_inst in D.
 exact (use_at G B R S Q (f 22) (g 6) s n start j u z D HS HQ HF HZ). Defined.

End ArithmeticAfterStep.
