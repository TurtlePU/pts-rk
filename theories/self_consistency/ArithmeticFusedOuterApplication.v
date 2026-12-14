(** The original normalized application closes the remaining outer rule.
    Each head returns the bounded pair on the original caller's window. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticDigitBounds
 ArithmeticFusedFutureFrameEntries ArithmeticFusedOuterApplicationFamily ArithmeticFusedOuterApplicationSelection ArithmeticFusedOuterApplicationDispatch
 ArithmeticFusedOuterNeutralSelection ArithmeticFusedOuterContractedBranch.
Module ArithmeticFusedOuterApplication.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition physical:ArithmeticFusedOuterApplicationFamily.physical.
Proof.
 apply ArithmeticFusedOuterApplicationDispatch.physical.
 - intros G X u V q H B VB b paid neutral.
   eapply (ArithmeticFusedOuterNeutralSelection.result G X u V q H B VB b neutral).
   eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact paid].
 - exact ArithmeticFusedOuterContractedBranch.contract.
Defined.
End ArithmeticFusedOuterApplication.
Print Assumptions ArithmeticFusedOuterApplication.physical.
