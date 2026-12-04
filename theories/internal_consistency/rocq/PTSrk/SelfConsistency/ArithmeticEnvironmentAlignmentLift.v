(** Construct binder lifting of alignment: fresh variable extension
    increments both cutoffs, and its original Shift is constructed internally. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticNumericConstructors ArithmeticShiftConstructors ArithmeticInterchangeCarrier
 ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup ArithmeticEnvironmentAlignmentShift.
Module ArithmeticEnvironmentAlignmentLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup.ArithmeticEnvironmentAlignmentSetup.
Definition lifted X:=binary GExtend X (unary TVar Zero).
Definition lift G P E j k F X Z (HM:derives G (conditions P))
 (BJ:derives G (Le (Succ j) (worker_bound P)))
 (HK:derives G (Le (Succ k) (worker_bound P)))
 (BN:derives G (Le (invoke Natural [Zero;Zero]) (completion_bound P)))
 (BX:derives G (Le (lifted X) (worker_bound P))) (BZ:derives G (Le (lifted Z) (worker_bound P)))
 (HI:derives G (aligned P j k E F)) (HX:derives G (envshift P E X)) (HZ:derives G (envshift P F Z)) :
 derives G (aligned P (Succ j) (Succ k) (lifted X) (lifted Z)).
Proof.
 assert (BV:derives G (Le (unary TVar Zero) (worker_bound P))) by
  (eapply transitive;[apply forget_successor,second_bound|exact BX]).
 eapply (step G P j (Succ k));[exact HM|exact BJ|exact HK|exact BX|exact BZ| |].
 - exact (ArithmeticEnvironmentAlignmentShift.through_shifts G P E j k F X Z HM (forget_successor G j (worker_bound P) BJ) HK HI HX HZ).
 - eapply (ArithmeticShiftConstructors.copy G true _ _ _ _ Zero);[exact (completion_model G P (core G P HM))| | |].
   + exact (ArithmeticNumericConstructors.zero G _ _ (completion_model G P (core G P HM)) BN).
   + apply successor_monotone,zero.
   + eapply ArithmeticInterchangeCarrier.head_bound;[exact (completion_capacity G P (core G P HM))|exact HK|exact BV|exact BV].
Defined.
End ArithmeticEnvironmentAlignmentLift.
Print Assumptions ArithmeticEnvironmentAlignmentLift.lift.
