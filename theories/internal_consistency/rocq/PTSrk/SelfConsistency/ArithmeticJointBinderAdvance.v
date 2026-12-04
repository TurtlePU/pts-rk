(** The constructed binder carries its advanced numerical state and actual
    context bounds on the very same four next-model witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedBlockMapping ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCallBounds ArithmeticBoundedWorkerLimitActions ArithmeticBoundedWorkerLimits
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypedEnvironmentSyntax ArithmeticJointWorkerState
 ArithmeticJointWorkerData ArithmeticJointWorkerDataGuards ArithmeticSupportedLiftInstances ArithmeticBinderPrefixes ArithmeticSupportedLiftUniformResult
 ArithmeticJointFrameSyntax.
Module ArithmeticJointBinderAdvance.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallBounds.ArithmeticCallBounds.
Definition frame_step G P Q N B b h i L C m Cb n Db d k E l F A T r Z z
 (HB:derives G (Le (numeral 5) b)) (HI:derives G (Le (Succ i) h))
 (HC:derives G (ArithmeticJointWorkerState.state N B b h i L C))
 (DI:derives G (Le d i)) (EC:derives G (Le E C)) (FC:derives G (Le F C))
 (HP:derives G (ArithmeticBinderPrefixes.state P Q m Cb n Db (Succ d) (Succ k) (binary GExtend E A) (Succ l) (binary GExtend F T)))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T)) :
 derives G (ArithmeticJointFrameSyntax.frame P Q (ArithmeticSupportedLiftInstances.output N L C z)
 B b h (Succ i) (ArithmeticJointWorkerData.logarithm L) (ArithmeticJointWorkerData.next_data N L C)
 m Cb n Db (Succ d) (Succ k) (binary GExtend E A) (Succ l) (binary GExtend F T)).
Proof.
 apply and_intro;[exact (ArithmeticJointWorkerState.step G N B b h i L C z HB HI HC)|].
 apply and_intro;[apply successor_monotone;exact DI|].
 assert (AB:derives G (Le A (ArithmeticBoundedWorkerLimits.data_worker N L))).
 { eapply transitive;[exact (ArithmeticSupportedLiftInstances.original_field G N r l Z A T 3 HW)|].
   apply forget_successor,forget_successor,ArithmeticBoundedWorkerLimits.data_cover_0. }
 assert (TB:derives G (Le T (ArithmeticBoundedWorkerLimits.data_worker N L))).
 { eapply transitive;[exact (ArithmeticSupportedLiftInstances.original_field G N r l Z A T 4 HW)|].
   apply forget_successor,forget_successor,ArithmeticBoundedWorkerLimits.data_cover_0. }
 apply and_intro;[exact (ArithmeticJointWorkerDataGuards.context G N L C E A EC AB)|].
 apply and_intro;[exact (ArithmeticJointWorkerDataGuards.context G N L C F T FC TB)|exact HP].
Defined.
Section Mode.
Variable retained:bool.
Definition construct_for G M B b h i S P Q N L C r m Cb n Db d k E l F A T Z
 (HB:derives G (Le (numeral 5) b)) (HI:derives G (Le (Succ i) h))
 (HC:derives G (ArithmeticJointWorkerState.state N B b h i L C))
 (DI:derives G (Le d i)) (EC:derives G (Le E C)) (FC:derives G (Le F C))
 (HP:derives G (ArithmeticBinderPrefixes.state P Q m Cb n Db (Succ d) (Succ k) (binary GExtend E A) (Succ l) (binary GExtend F T)))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T))
 (HU:derives G ((ArithmeticSupportedLiftUniformResult.package_for retained) M S P Q N L C r m Cb n Db d k E l F A T Z)) :
 derives G ((ArithmeticJointFrameSyntax.package_for retained) M B b h i S P Q N L C r m Cb n Db d k E l F A T Z).
Proof.
 pose proof (push 4 M G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite ArithmeticCallSyntax.numeral_rename in PB.
 pose proof (push 4 M G _ HI) as PI;unfold raise in PI;cbn [rename_formula] in PI.
 pose proof (push 4 M G _ HC) as PC;unfold raise in PC;rewrite ArithmeticJointWorkerState.state_rename in PC.
 pose proof (push 4 M G _ DI) as PD;unfold raise in PD;cbn [rename_formula] in PD.
 pose proof (push 4 M G _ EC) as PE;unfold raise in PE;cbn [rename_formula] in PE.
 pose proof (push 4 M G _ FC) as PF;unfold raise in PF;cbn [rename_formula] in PF.
 pose proof (push 4 M G _ HP) as PP;unfold raise in PP;rewrite ArithmeticBinderPrefixes.state_rename,!ArithmeticBoundedWorkerLimitActions.binary_rename in PP.
 pose proof (push 4 M G _ HW) as PW;unfold raise in PW;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in PW.
 unfold ArithmeticJointFrameSyntax.package_for,ArithmeticSupportedLiftUniformResult.package_for in *.
 eapply ArithmeticBoundedBlockMapping.map_block;[|exact HU].
 unfold ArithmeticJointFrameSyntax.point_for;apply and_intro;[|apply here].
 eapply frame_step;[apply under;exact PB|apply under;exact PI|apply under;exact PC|apply under;exact PD|
 apply under;exact PE|apply under;exact PF|apply under;exact PP|apply under;exact PW].
Defined.
End Mode.
Definition construct := construct_for false.
End ArithmeticJointBinderAdvance.
Print Assumptions ArithmeticJointBinderAdvance.frame_step.
Print Assumptions ArithmeticJointBinderAdvance.construct.
