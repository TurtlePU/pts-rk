(** Pay for arbitrary-length path replay when the physical observer is selected. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions
 ArithmeticTypedModelSyntax ArithmeticTypingOffsetSetup ArithmeticFusedZeroSelection ArithmeticFusedZeroApplicationClosure
 ArithmeticFusedCapturedNumerics ArithmeticFusedFutureFrameEntries ArithmeticFusedReentryCarrier ArithmeticFusedFutureObserverChoice
 ArithmeticFusedFramedFunding ArithmeticFusedIndexedApplicationSquare ArithmeticFusedIndexedApplicationBudget.
Module ArithmeticFusedIndexedApplicationPhysical.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Definition room G s R T W I (x:=ArithmeticFusedCapturedNumerics.carrier s) (q:=ArithmeticFusedFutureFrameEntries.target s)
 (H:=ArithmeticTypedModelSyntax.instance (ArithmeticFusedReentryCarrier.terminal x) R T W I)
 (m:derives G (ArithmeticTypingOffsetSetup.conditions q)):derives G
 (ArithmeticFusedIndexedApplicationSquare.room q (ArithmeticFusedFramedFunding.price0 x) (ArithmeticFusedZeroApplicationClosure.capacity H)).
Proof.
 eapply (ArithmeticFusedIndexedApplicationBudget.room G q x);[exact m|unfold ArithmeticFusedReentryCarrier.target;ArithmeticFusedZeroSelection.pick|apply ArithmeticFusedFutureObserverChoice.replay_input].
Defined.
End ArithmeticFusedIndexedApplicationPhysical.
Print Assumptions ArithmeticFusedIndexedApplicationPhysical.room.
