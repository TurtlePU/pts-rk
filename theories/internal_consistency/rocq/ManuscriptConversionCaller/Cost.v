(** The caller pays the initial erasure reserve and the whole six-rule body walk from the original application key. *)
From Stdlib Require Import Lia PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPricedReturn Require Heights.
From ManuscriptPricedFire Require Bills.
From ManuscriptPricedFireBody Require Account.
From ManuscriptRetainedBudget Require Budget.
From ManuscriptConversionPrice Require Reserve.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation scale := Heights.scale.
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation Q := Double.ceiling.

Theorem height G z (pos:le G (Succ Zero) z) :
 le G (Budget.height (Double.score (Reserve.padded (Account.operand z) (Account.operator z)) (Account.operator z)) (Account.operator z))
      (scale 47 z).
Proof.
 pose (d:=Account.label G 27 z (scale 27 z) pos (reflexive _ _)).
 pose (h:=Account.label G 0 z z pos (Heights.start G z)).
 assert (inputs:le G (Add (Account.operand z) (Account.operator z)) (scale 35 z)).
 { apply Heights.add;[exact d|eapply Bills.widen;[|exact h];lia]. }
 pose (succ_inputs:=Heights.steps G 1 35 z _ ltac:(pose proof (Nat.pow_nonzero 2 35 ltac:(lia));lia) pos inputs).
 pose (erasure:=Heights.times G 256 8 36 z _ ltac:(vm_compute;lia) succ_inputs).
 assert (pad:le G (Reserve.padded (Account.operand z) (Account.operator z)) (scale 45 z)).
 { apply Heights.steps;[|exact pos|exact erasure].
   eapply Nat.le_trans with (m:=2^8);[cbn;lia|apply Nat.pow_le_mono_r;lia]. }
 assert (eight:le G (Double.score (Reserve.padded (Account.operand z) (Account.operator z)) (Account.operator z)) (scale 46 z)).
 { apply Heights.add; [exact pad|]. eapply Bills.widen; [|exact (Heights.times G 8 3 7 z _ ltac:(vm_compute;lia) h)];lia. }
 apply Heights.add; [exact eight|].
 eapply Bills.widen; [|exact (Heights.times G 64 6 7 z _ ltac:(vm_compute;lia) h)];lia.
Qed.
Lemma selected G z q (positive:le G (Succ Zero) z)
 (priced:le G q (Q (Budget.height (Double.score (Reserve.padded (Account.operand z) (Account.operator z)) (Account.operator z)) (Account.operator z)))) :
 le G q (Q (scale 48 z)).
Proof. eapply transitive; [exact priced|apply Double.mono].
 eapply Bills.widen; [|apply height,positive];lia. Qed.
Print Assumptions height.
Print Assumptions selected.
