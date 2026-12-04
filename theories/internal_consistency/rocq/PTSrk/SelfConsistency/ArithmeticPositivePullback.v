(** Pull back an accepted target normal step across any positive Standard head prefix. The proof exports the exact decremented continuation into a fixed genuine model setup, invokes original-step standardization, and retains the target-node quantitative bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPositivePullbackSyntax ArithmeticProgressEnlargement ArithmeticStandardProgressSetup ArithmeticStandardProgressSyntax ArithmeticStandardProgressBounds ArithmeticStandardExtensionSetup ArithmeticStandardProgram ArithmeticNormalStepProgram ArithmeticOriginalStepProgram ArithmeticAfterStep ArithmeticAfterStepSyntax ArithmeticTermNodesProgram ArithmeticCountedModelBounds.
Module ArithmeticPositivePullback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPositivePullbackSyntax.ArithmeticPositivePullbackSyntax.
Definition point G B R N H S K D Q C U V L E f g W X Y Z n t u v z j s k
 (MP:derives G (ArithmeticStandardProgressSetup.models B R (Succ B) N H S K D Q))
 (MR:derives G (model B R (Succ B)))
 (ME:derives G (ArithmeticStandardExtensionSetup.models C U V L E f g))
 (HB:derives G (Le (ArithmeticStandardProgressBounds.limit B) C))
 (HW:derives G (Le W C))
 (MX:derives G (ArithmeticNormalStepProgram.model W N (Succ B) X))
 (MY:derives G (ArithmeticNormalStepProgram.model C V (Succ C) Y))
 (MZ:derives G (ArithmeticOriginalStepProgram.model C U (Succ C) Z))
 (HS:derives G (fact R (Succ B) Scope [n;u]))
 (HF:derives G (ArithmeticNormalStepProgram.fact W X ArithmeticNormalStepProgram.Step [n;u;v]))
 (HZ:derives G (ArithmeticTermNodesProgram.fact (ArithmeticCountedModelBounds.nodes C) (f 22) u z))
 (HP:derives G (ArithmeticStandardProgressSyntax.step_point B D Q n t j u s k)) :
 derives G (result B C Y (g 6) n t u v z j).
Proof.
 pose proof (and_left _ _ _ HP) as HJ;pose proof (and_left _ _ _ (and_right _ _ _ HP)) as HE.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) as HSTEP.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) as HCONT.
 eapply (introduce _ _ _ _ _ _ _ _ _ _ _ s).
 - eapply transitive;[apply reflects;exact (field_bound G Q (Succ (ArithmeticStandardProgressBounds.limit B)) Context [n;t;s] 2 HSTEP)|exact HB].
 - unfold ArithmeticPositivePullbackSyntax.point;apply and_intro;[exact HE|apply and_intro].
   + exact (ArithmeticProgressEnlargement.normal_step G B R N H S K D Q C U V L E f g (ArithmeticStandardProgressBounds.limit B) Q Y ArithmeticNormalStepProgram.Step [n;t;s] MP MR ME HB HB (ArithmeticStandardProgressSetup.normal_step G B R (Succ B) N H S K D Q MP) MY HSTEP).
   + eapply ArithmeticAfterStepSyntax.enlarge;[apply reflexive| |].
     * apply forget_successor;eapply left_equality;[exact HJ|apply reflexive].
     * eapply ArithmeticAfterStep.transport;[exact ME|exact MZ| | | |exact HZ].
       -- exact (ArithmeticProgressEnlargement.scope G B R N H S K D Q C U V L E f g n u MP MR ME HB HS).
       -- exact (ArithmeticProgressEnlargement.original_step G B R N H S K D Q C U V L E f g W X Y Z n u v MP MR ME HB HW MX MY MZ HF).
       -- exact (ArithmeticProgressEnlargement.standard G B R N H S K D Q C U V L E f g n s k u MP MR ME HB HCONT).
Defined.
Definition transport G B R N H S K D Q C U V L E f g W X Y Z n t u v z j
 (MP:derives G (ArithmeticStandardProgressSetup.models B R (Succ B) N H S K D Q))
 (MR:derives G (model B R (Succ B)))
 (ME:derives G (ArithmeticStandardExtensionSetup.models C U V L E f g))
 (HB:derives G (Le (ArithmeticStandardProgressBounds.limit B) C))
 (HW:derives G (Le W C))
 (MX:derives G (ArithmeticNormalStepProgram.model W N (Succ B) X))
 (MY:derives G (ArithmeticNormalStepProgram.model C V (Succ C) Y))
 (MZ:derives G (ArithmeticOriginalStepProgram.model C U (Succ C) Z))
 (HS:derives G (fact R (Succ B) Scope [n;u]))
 (HF:derives G (ArithmeticNormalStepProgram.fact W X ArithmeticNormalStepProgram.Step [n;u;v]))
 (HZ:derives G (ArithmeticTermNodesProgram.fact (ArithmeticCountedModelBounds.nodes C) (f 22) u z))
 (HP:derives G (ArithmeticStandardProgressSyntax.positive B D Q n t j u)) :
 derives G (result B C Y (g 6) n t u v z j).
Proof.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ MP) as PMP;unfold raise in PMP;rewrite ArithmeticStandardProgressSetup.models_rename in PMP;cbn [rename_formula rename_term map] in PMP.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR;cbn [rename_formula rename_term map] in PMR.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ ME) as PME;unfold raise in PME;rewrite ArithmeticStandardExtensionSetup.models_rename in PME;cbn [rename_formula rename_term map] in PME.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula rename_term map] in PHB. rewrite ArithmeticStandardProgressBounds.limit_rename in PHB.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ HW) as PHW;unfold raise in PHW;cbn [rename_formula rename_term map] in PHW.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ MX) as PMX;unfold raise in PMX;rewrite ArithmeticNormalStepProgram.model_rename in PMX;cbn [rename_formula rename_term map] in PMX.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ MY) as PMY;unfold raise in PMY;rewrite ArithmeticNormalStepProgram.model_rename in PMY;cbn [rename_formula rename_term map] in PMY.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ MZ) as PMZ;unfold raise in PMZ;rewrite ArithmeticOriginalStepProgram.model_rename in PMZ;cbn [rename_formula rename_term map] in PMZ.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [rename_formula rename_term map] in PHS.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ HF) as PHF;unfold raise in PHF;rewrite ArithmeticNormalStepProgram.fact_rename in PHF;cbn [rename_formula rename_term map] in PHF.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ HZ) as PHZ;unfold raise in PHZ;rewrite ArithmeticTermNodesProgram.fact_rename,ArithmeticCountedModelBounds.nodes_rename in PHZ;cbn [rename_formula rename_term map] in PHZ.
 unfold ArithmeticStandardProgressSyntax.positive in HP;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
 unfold raise;rewrite result_rename.
 eapply (point _ (up 2 B) (up 2 R) (up 2 N) (up 2 H) (up 2 S) (up 2 K) (up 2 D) (up 2 Q) (up 2 C) (up 2 U) (up 2 V) (up 2 L) (up 2 E) (fun k=>up 2 (f k)) (fun k=>up 2 (g k)) (up 2 W) (up 2 X) (up 2 Y) (up 2 Z) (up 2 n) (up 2 t) (up 2 u) (up 2 v) (up 2 z) (up 2 j) (Var 1) (Var 0));[apply under;exact PMP|apply under;exact PMR|apply under;exact PME|apply under;exact PHB|apply under;exact PHW|apply under;exact PMX|apply under;exact PMY|apply under;exact PMZ|apply under;exact PHS|apply under;exact PHF|apply under;exact PHZ|apply here].
Defined.

End ArithmeticPositivePullback.
