(** Compute expression heights compositionally without expanding nested
    pairing trees. These are native syntax equalities for proved EA budgets. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTreeCodes ArithmeticCheckerProgram
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticTermTowerBounds.
Module ArithmeticCallTowerHeights.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Definition pair_height a b:=2+Nat.max (2+Nat.max 32 (3+Nat.max (2+Nat.max a b) (2+Nat.max a b))) a.
Lemma numeral_height n : height (numeral n)=n.
Proof. induction n;cbn [numeral height];congruence. Qed.
Lemma pair_height_exact a b : height (pair_term a b)=pair_height (height a) (height b).
Proof. unfold pair_term,pair_height;cbn [height];reflexivity. Qed.
Lemma tuple_height xs : height (tuple_term xs)=fold_right pair_height 0 (map height xs).
Proof. induction xs;cbn [tuple_term map fold_right];[reflexivity|rewrite pair_height_exact,IHxs;reflexivity]. Qed.
Lemma call_height op xs : height (invoke op xs)=pair_height (opcode_number op) (fold_right pair_height 0 (map height xs)).
Proof. unfold invoke;rewrite pair_height_exact,numeral_height,tuple_height;reflexivity. Qed.
Lemma level_height k e : height (ArithmeticCallEnvelope.level k e)=3*k+height e.
Proof. induction k;cbn [ArithmeticCallEnvelope.level];[reflexivity|].
 unfold ArithmeticPairEnvelope.next;cbn [height];rewrite Nat.max_id,IHk;lia. Qed.
Lemma ambient_height e : height (ArithmeticNumericEnvelopes.ambient e)=3+Nat.max 16 (S (height e)).
Proof. unfold ArithmeticNumericEnvelopes.ambient,ArithmeticNumericEnvelopes.exponent;cbn [height];reflexivity. Qed.
End ArithmeticCallTowerHeights.
Print Assumptions ArithmeticCallTowerHeights.call_height.
Print Assumptions ArithmeticCallTowerHeights.level_height.
