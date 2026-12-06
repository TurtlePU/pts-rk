(** Eliminate both literal EnvShift clauses. The nonempty pair uses
    supported heads and the strictly smaller length invariant; empty outputs
    have no matching lookups. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportSyntax
 ArithmeticReadbackSupportEntry ArithmeticHornProofs ArithmeticEnvironmentScopeCases ArithmeticEnvironmentLookupViews
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticEnvironmentReadbackProgram.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentLookupReconstruction
 ArithmeticHereditaryConstructors ArithmeticStructuralCallBounds ArithmeticCallSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportProjection
 ArithmeticReadbackSupportEnvironment ArithmeticReadbackRecoveryBounds ArithmeticInductionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportShiftSetup.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportShiftValues.
Module ArithmeticReadbackSupportShiftNodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.
Import ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Import ArithmeticReadbackSupportShiftSetup.ArithmeticReadbackSupportShiftSetup.
Definition left_empty G P n k (E F:term) D Q b (HM:derives G (conditions P)) :
 branch ArithmeticHereditaryProgram.shift_empty G (map_bound P) (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvShift [E;D]) (target P n k D Q b).
Proof.
 unfold branch;rewrite ArithmeticQuantifierBlocks.raise_zero.
 match goal with |-derives ?Ctx _=>pose proof (argument Ctx ArithmeticHereditaryProgram.shift_empty (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [atom GEmpty;atom GEmpty] [E;D] 1 eq_refl (here _ _)) as ED end.
 cbn [nth local_count] in ED;unfold up in ED;rewrite term_identity in ED.
 eapply target_E_equal;[exact ED|apply ArithmeticReadbackSupportShiftValues.empty_left;apply under;exact HM].
Defined.
Definition right_empty G P n k (E F:term) D Q b (HM:derives G (conditions P)) :
 branch ArithmeticHereditaryProgram.shift_empty G (map_bound P) (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvShift [F;Q]) (target P n k D Q b).
Proof.
 unfold branch;rewrite ArithmeticQuantifierBlocks.raise_zero.
 match goal with |-derives ?Ctx _=>pose proof (argument Ctx ArithmeticHereditaryProgram.shift_empty (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [atom GEmpty;atom GEmpty] [F;Q] 1 eq_refl (here _ _)) as EQ end.
 cbn [nth local_count] in EQ;unfold up in EQ;rewrite term_identity in EQ.
 eapply target_F_equal;[exact EQ|apply ArithmeticReadbackSupportShiftValues.empty_right;apply under;exact HM].
Defined.
Definition right_extension G P k n E a D x F Q b
 (HM:derives G (conditions P)) (HP:derives G (at_length P k))
 (HE:derives G (source P n (Succ k) (binary GExtend E a) F b))
 (HD:derives G (mapped P E D)) (HA:derives G (shifted P a x))
 (HO:derives G (post P n (Succ k) (binary GExtend E a) F b (binary GExtend D x) Q)) :
 branch ArithmeticHereditaryProgram.shift_extension G (map_bound P) (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvShift [F;Q])
 (target P (Succ n) (Succ k) (binary GExtend D x) Q b).
Proof.
 unfold branch.
 pose proof (push 4 (map_bound P) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 4 (map_bound P) G _ HP) as PHP;unfold ArithmeticQuantifierBlocks.raise in PHP;rewrite at_rename in PHP.
 pose proof (push 4 (map_bound P) G _ HE) as PHE;unfold ArithmeticQuantifierBlocks.raise in PHE;rewrite source_rename,binary_rename in PHE.
 pose proof (push 4 (map_bound P) G _ HD) as PHD;unfold ArithmeticQuantifierBlocks.raise in PHD;rewrite mapped_rename in PHD.
 pose proof (push 4 (map_bound P) G _ HA) as PHA;unfold ArithmeticQuantifierBlocks.raise in PHA;rewrite shifted_rename in PHA.
 pose proof (push 4 (map_bound P) G _ HO) as PHO;unfold ArithmeticQuantifierBlocks.raise in PHO;rewrite post_rename,!binary_rename in PHO.
 unfold ArithmeticQuantifierBlocks.raise;rewrite target_rename,binary_rename;cbn [rename_term].
 match goal with |-derives ?Ctx _=>
 pose proof (argument Ctx ArithmeticHereditaryProgram.shift_extension (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift)
 [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [F;Q] 0 eq_refl (here _ _)) as RE;
 pose proof (argument Ctx ArithmeticHereditaryProgram.shift_extension (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift)
 [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [F;Q] 1 eq_refl (here _ _)) as RO;
 pose proof (recursive_premise Ctx ArithmeticHereditaryProgram.shift_extension (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvShift [F;Q])
 0 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as RM;
 pose proof (external_premise Ctx ArithmeticHereditaryProgram.shift_extension (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvShift [F;Q])
 0 Shift [Zero;Var 1;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as RS
 end.
 cbn [nth local_count] in RE,RO,RM,RS.
 eapply target_F_equal;[exact RO|].
 eapply (ArithmeticReadbackSupportShiftValues.node _ (up_parameters 4 P) (up 4 k) (up 4 n)
 (up 4 E) (up 4 a) (Var 0) (Var 1) (up 4 D) (up 4 x) (Var 2) (Var 3) (up 4 b)).
 - relax PHM.
 - relax PHP.
 - eapply source_F_equal;[apply symmetry;exact RE|relax PHE].
 - relax PHD.
 - exact RM.
 - relax PHA.
 - exact RS.
 - eapply post_Y_equal;[apply symmetry;exact RO|].
   eapply post_F_equal;[apply symmetry;exact RE|relax PHO].
Defined.
Definition right_step G P k n E a D x F Q b
 (HM:derives G (conditions P)) (HP:derives G (at_length P k))
 (HE:derives G (source P n (Succ k) (binary GExtend E a) F b))
 (HD:derives G (mapped P E D)) (HA:derives G (shifted P a x))
 (HQ:derives G (mapped P F Q))
 (HO:derives G (post P n (Succ k) (binary GExtend E a) F b (binary GExtend D x) Q)) :
 derives G (target P (Succ n) (Succ k) (binary GExtend D x) Q b).
Proof.
 eapply ArithmeticHereditaryFacts.cases;[|exact (map_model G P HM)|exact HQ].
 split;[exact (right_empty G P (Succ n) (Succ k) E F (binary GExtend D x) Q b HM)|].
 split;[exact (right_extension G P k n E a D x F Q b HM HP HE HD HA HO)|exact tt].
Defined.
Definition left_extension G P k n E F D Q b
 (HM:derives G (conditions P)) (HP:derives G (at_length P k))
 (HE:derives G (source P n (Succ k) E F b))
 (HQ:derives G (mapped P F Q))
 (HO:derives G (post P n (Succ k) E F b D Q)) :
 branch ArithmeticHereditaryProgram.shift_extension G (map_bound P) (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvShift [E;D])
 (target P (Succ n) (Succ k) D Q b).
Proof.
 unfold branch.
 pose proof (push 4 (map_bound P) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 4 (map_bound P) G _ HP) as PHP;unfold ArithmeticQuantifierBlocks.raise in PHP;rewrite at_rename in PHP.
 pose proof (push 4 (map_bound P) G _ HE) as PHE;unfold ArithmeticQuantifierBlocks.raise in PHE;rewrite source_rename in PHE.
 pose proof (push 4 (map_bound P) G _ HQ) as PHQ;unfold ArithmeticQuantifierBlocks.raise in PHQ;rewrite mapped_rename in PHQ.
 pose proof (push 4 (map_bound P) G _ HO) as PHO;unfold ArithmeticQuantifierBlocks.raise in PHO;rewrite post_rename in PHO.
 unfold ArithmeticQuantifierBlocks.raise;rewrite target_rename;cbn [rename_term].
 match goal with |-derives ?Ctx _=>
 pose proof (argument Ctx ArithmeticHereditaryProgram.shift_extension (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift)
 [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;D] 0 eq_refl (here _ _)) as LE;
 pose proof (argument Ctx ArithmeticHereditaryProgram.shift_extension (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift)
 [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;D] 1 eq_refl (here _ _)) as LO;
 pose proof (recursive_premise Ctx ArithmeticHereditaryProgram.shift_extension (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvShift [E;D])
 0 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as LM;
 pose proof (external_premise Ctx ArithmeticHereditaryProgram.shift_extension (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvShift [E;D])
 0 Shift [Zero;Var 1;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as LS
 end.
 cbn [nth local_count] in LE,LO,LM,LS.
 eapply target_E_equal;[exact LO|].
 eapply (right_step _ (up_parameters 4 P) (up 4 k) (up 4 n)
 (Var 0) (Var 1) (Var 2) (Var 3) (up 4 F) (up 4 Q) (up 4 b)).
 - relax PHM.
 - relax PHP.
 - eapply source_E_equal;[apply symmetry;exact LE|relax PHE].
 - exact LM.
 - exact LS.
 - relax PHQ.
 - eapply post_X_equal;[apply symmetry;exact LO|].
   eapply post_E_equal;[apply symmetry;exact LE|relax PHO].
Defined.
Definition point_step G P k n E F D Q b
 (HM:derives G (conditions P)) (HP:derives G (at_length P k))
 (HE:derives G (source P n (Succ k) E F b))
 (HD:derives G (mapped P E D)) (HQ:derives G (mapped P F Q))
 (HO:derives G (post P n (Succ k) E F b D Q)) :
 derives G (target P (Succ n) (Succ k) D Q b).
Proof.
 eapply ArithmeticHereditaryFacts.cases;[|exact (map_model G P HM)|exact HD].
 split;[exact (left_empty G P (Succ n) (Succ k) E F D Q b HM)|].
 split;[exact (left_extension G P k n E F D Q b HM HP HE HQ HO)|exact tt].
Defined.
End ArithmeticReadbackSupportShiftNodes.
Print Assumptions ArithmeticReadbackSupportShiftNodes.point_step.
