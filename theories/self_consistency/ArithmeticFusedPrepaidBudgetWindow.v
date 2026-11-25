(** The table selected for the strict operands is itself a ready physical
    frame.  Enlarge only the bound on the sixteen frame coordinates. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureWindow
 ArithmeticFusedFutureFamilyInstance ArithmeticFusedApplicationRange.
Module ArithmeticFusedPrepaidBudgetWindow.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module A:=ArithmeticFusedApplicationRange.ArithmeticFusedApplicationRange.
Module Win:=ArithmeticFusedFutureWindow.ArithmeticFusedFutureWindow.
Definition ready G s v w Z e I (known:C.ready G s v w Z) (within:derives G (Le e (remaining v)))
 (bounded:derives G (Le I (A.capacity s))) (table:derives G (Win.point s v e I)):
 C.ready G s (Win.narrow v e I) w (A.box s Z).
Proof.
 refine (C.Ready G s (Win.narrow v e I) w (A.box s Z) (C.width_eq known) (C.bound_eq known) (C.price_eq known) (C.clock_eq known) _ _).
 - intros i;destruct i;try first [exact (C.facts known C.OriginModel)|exact (C.facts known C.Funding)|
   exact (and_right _ _ _ table)|exact (C.facts known C.Retained)|exact (C.facts known C.SourceFloor)|
   exact (C.facts known C.Profile)|exact (and_left _ _ _ table)|exact (C.facts known C.RootWf)].
   + eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact within|exact (C.facts known C.TimeRoom)].
   + pose proof (C.facts known C.Capacities) as caps.
     unfold C.law,C.capacities in *;repeat apply and_intro.
     all: eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
     all:
     first [exact (and_left _ _ _ caps)|exact (and_left _ _ _ (and_right _ _ _ caps))|
      exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ caps)))|
      exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ caps))))|
      exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ caps))))].
 - intros i small;destruct (Nat.eq_dec i 15) as [->|other].
   + eapply transitive;[exact bounded|apply ArithmeticDigitBounds.extend_left].
   + eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
     replace (ArithmeticFusedFutureFamilyInstance.coordinates (physical s) (Win.narrow v e I) i) with
       (ArithmeticFusedFutureFamilyInstance.coordinates (physical s) v i).
     * exact (C.fields known i small).
     * destruct i as [|i];[reflexivity|];do 14 (destruct i as [|i];[reflexivity|]);lia.
Defined.
End ArithmeticFusedPrepaidBudgetWindow.
Print Assumptions ArithmeticFusedPrepaidBudgetWindow.ready.
