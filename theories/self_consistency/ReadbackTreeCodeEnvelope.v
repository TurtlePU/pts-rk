(** Native envelope for the ORIGINAL polynomial-pair arithmetic tree code.
    This is separate from the binary input-proof encoding. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticTreeCodes
 PositiveNormalizationSubstitutionOutput.
Module ReadbackTreeCodeEnvelope.
Import StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 PositiveNormalizationSubstitutionOutput.PositiveNormalizationSubstitutionOutput.

Definition exponent s:=6*4^s.
Definition envelope s:=2^(exponent s).
Lemma exponent_monotone a b : a<=b -> exponent a<=exponent b.
Proof. intro H;unfold exponent;apply Nat.mul_le_mono_l;apply Nat.pow_le_mono_r;lia. Qed.
Lemma envelope_monotone a b : a<=b -> envelope a<=envelope b.
Proof. intro H;apply Nat.pow_le_mono_r;[lia|apply exponent_monotone;exact H]. Qed.
Lemma pair_padding x y : pair x y+16<=(x+y+16)*(x+y+16).
Proof. unfold pair;nia. Qed.
Lemma pair_envelope e x y : x+16<=2^e -> y+16<=2^e ->
 pair x y+16<=2^(2*(e+1)).
Proof.
 intros HX HY;eapply Nat.le_trans;[apply pair_padding|].
 replace (2*(e+1)) with (S e+S e) by lia.
 rewrite Nat.pow_add_r,Nat.pow_succ_r'.
 apply Nat.mul_le_mono;lia.
Qed.
Lemma pair_exponent a b : 2*(exponent (a+b)+1)<=exponent (S(a+b)).
Proof.
 unfold exponent;rewrite Nat.pow_succ_r';pose proof (power_positive 4 (a+b) ltac:(lia));nia.
Qed.
Theorem tree_envelope c : encode c+16<=envelope (code_size c).
Proof.
 induction c as [t|a HA b HB].
 - eapply Nat.le_trans with (m:=2^6);[pose proof (tag_bound t);change (tag_number t+16<=64);lia|].
   apply Nat.pow_le_mono_r;[lia|change (6<=24);lia].
 - cbn [encode code_size].
   assert (EA:encode a+16<=2^(exponent (code_size a+code_size b))).
   { eapply Nat.le_trans;[exact HA|];apply envelope_monotone;lia. }
   assert (EB:encode b+16<=2^(exponent (code_size a+code_size b))).
   { eapply Nat.le_trans;[exact HB|];apply envelope_monotone;lia. }
   eapply Nat.le_trans;[exact (pair_envelope _ _ _ EA EB)|].
   apply Nat.pow_le_mono_r;[lia|apply pair_exponent].
Qed.
Theorem tree_bound c s : code_size c<=s -> encode c<envelope s.
Proof.
 intro H;pose proof (tree_envelope c);pose proof (envelope_monotone _ _ H);lia.
Qed.
End ReadbackTreeCodeEnvelope.
