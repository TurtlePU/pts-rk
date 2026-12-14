(** Binder lifting constructs the fresh variable's Shift and extends the map
    already constructed between both shifted tails. Only numeric covers remain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticNumericConstructors ArithmeticShiftConstructors ArithmeticInterchangeCarrier
 ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticEnvironmentMapShift.
Module ArithmeticEnvironmentMapLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.ArithmeticEnvironmentMapOperations.
Definition lifted X:=binary GExtend X (unary TVar Zero).
Definition lift G P E k F X Z (HM:derives G (conditions P))
 (HK:derives G (Le (Succ k) (worker_bound P)))
 (BN:derives G (Le (invoke Natural [Zero;Zero]) (completion_bound P)))
 (BX:derives G (Le (lifted X) (worker_bound P))) (BZ:derives G (Le (lifted Z) (worker_bound P)))
 (HI:derives G (mapped P k E F)) (HX:derives G (envshift P E X)) (HZ:derives G (envshift P F Z)) :
 derives G (mapped P (Succ k) (lifted X) (lifted Z)).
Proof.
 assert (BV:derives G (Le (unary TVar Zero) (worker_bound P))) by
  (eapply transitive;[apply forget_successor,second_bound|exact BX]).
 eapply (extension G P (Succ k));[exact HM|exact HK|exact BX|exact BZ| |].
 - exact (ArithmeticEnvironmentMapShift.through_shifts G P E k F X Z HM HK HI HX HZ).
 - eapply (ArithmeticShiftConstructors.copy G true _ _ _ _ Zero);[exact (completion_model G P HM)| | |].
   + exact (ArithmeticNumericConstructors.zero G _ _ (completion_model G P HM) BN).
   + apply successor_monotone,zero.
   + eapply ArithmeticInterchangeCarrier.head_bound;[exact (completion_capacity G P HM)|exact HK|exact BV|exact BV].
Defined.
End ArithmeticEnvironmentMapLift.
Print Assumptions ArithmeticEnvironmentMapLift.lift.
