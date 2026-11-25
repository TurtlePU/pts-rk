(** The selected physical prefix pays for each captured application readback.
    This closes the remembered source induction at an actual restart. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmetic ArithmeticFusedFutureFrameEntries
 ArithmeticFusedCapturedPrefix ArithmeticFusedFramedRows ArithmeticFusedFramedRowsDispatch ArithmeticFusedFramedSetup
 ArithmeticFusedFramedPhysical ArithmeticFusedFramedComplete ArithmeticFusedIndexedApplicationPhysical ArithmeticTypingOffsetSetup.
Module ArithmeticFusedFramedPaid.
Import ElementaryArithmetic.ElementaryArithmetic.
Definition rules G O s v k C rs ns sel rt nt wt it g PF e
 (phase:=ArithmeticFusedCapturedPrefix.phase O s v k C rs ns sel rt nt wt it)
 (p:=ArithmeticFusedFramedPhysical.parameters O s v (ArithmeticFusedFramedRows.F.terminal phase) g)
 (setup:ArithmeticFusedFramedSetup.ready G phase p)
 (target:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticFusedFutureFrameEntries.target s))):
 ArithmeticFusedFramedRowsDispatch.critical G PF (phase,p) e.
Proof.
 apply (ArithmeticFusedFramedComplete.rules _ _ _ _ _ setup).
 exact (ArithmeticFusedIndexedApplicationPhysical.room G s rt nt wt it target).
Defined.
End ArithmeticFusedFramedPaid.
Print Assumptions ArithmeticFusedFramedPaid.rules.
