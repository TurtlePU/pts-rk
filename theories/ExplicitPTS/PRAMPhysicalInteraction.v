From Stdlib Require Import Arith.PeanoNat List Bool.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVerifier NetFullRun
 PRAMSerialVerifier PRAMIntegratedSerial RAMIntegratedRate.

(** One fixed machine for all input lengths, including malformed binary
    tapes. The two coefficients in each bound depend only on the format
    and on the published word-width multiplier. *)
Theorem verification mode c:2<=c -> exists a C d P e,
 PRAMIntegratedSerial.balanced a mode c P e /\ PRAMIntegratedSerial.serial a mode c C d.
Proof.
 intros C;destruct(RAMIntegratedRate.balanced_rate mode c)as [a [P [e T]]];
 destruct(PRAMIntegratedSerial.serial_from_balanced a mode c P e C T)as [K Ends];
 exists a,K,(S e),P,e;auto.
Qed.
