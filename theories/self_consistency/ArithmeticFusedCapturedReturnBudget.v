(** A paid insertion can increase the storage index by its whole amount.
    Its charge was already counted in the physical duration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionAssociativity
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticTypedEnvironmentSyntax ArithmeticFusedClosureIndex
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureMapChoice ArithmeticFusedZeroSelection ArithmeticFusedCapturedNumerics.
Module ArithmeticFusedCapturedReturnBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h) in field v].
Definition spent G q j tick d (old:derives G (ArithmeticFusedClosureIndex.live q j tick)):
 derives G (ArithmeticFusedClosureIndex.live (Add q d) j (Add tick d)).
Proof. unfold ArithmeticFusedClosureIndex.live,ArithmeticFusedClosureIndex.index.
 eapply right_equality;[apply ArithmeticAdditionAssociativity.associative|apply ArithmeticAdditionOrder.monotone;[exact old|apply reflexive]].
Defined.
Definition paid G s v O q j C t B n D d I k X
 (same:tick v=passed v) (size:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (started:derives G (start s v)) (small:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s)))
 (old:derives G (ArithmeticFusedClosureIndex.live q j (tick v)))
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing O j C t B))
 (ask:derives G (ArithmeticFusedFutureGuardedWorld.world (ArithmeticFusedFutureGuardedFrame.worlds s v) d I n D k X)):
 derives G (And (ArithmeticFusedClosureIndex.live (Add q d) j (Add (tick v) d)) (Le (Add q d) (bound s))).
Proof.
 pose proof (spent _ _ _ _ d old) as used;apply and_intro;[exact used|rewrite size].
 eapply ArithmeticFusedClosureIndex.live_room;[exact used| |rewrite same].
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;
    exact (ArithmeticCheckerFacts.field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
    [j;C;t;B] 0 typed)|].
   eapply transitive;[apply ArithmeticFusedCapturedNumerics.normal_old|exact small].
 - eapply transitive with (t:=Add (passed v) (remaining v));
   [apply ArithmeticAdditionOrder.monotone;[apply reflexive|field (and_left _ _ _ ask)]|field started].
Defined.
End ArithmeticFusedCapturedReturnBudget.
Print Assumptions ArithmeticFusedCapturedReturnBudget.paid.
