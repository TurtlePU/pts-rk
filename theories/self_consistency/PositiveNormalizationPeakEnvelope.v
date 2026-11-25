(** A depth-indexed numerical cap for literal syntax operations. The local
    polynomial is the existing declared primitive envelope. Iteration depth
    is supplied independently of accumulated history. These lemmas do not
    assert any worker, native-witness, runtime or arithmetic-domain bound. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import PositiveNormalizationSyntaxBounds
  PositiveNormalizationExecutionEnvelope.

Module PositiveNormalizationPeakEnvelope.
Import PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationExecutionEnvelope.PositiveNormalizationExecutionEnvelope.

Definition peak_cap k s := iterate primitive_envelope k s.

Lemma peak_cap_zero s : peak_cap 0 s=s.
Proof. reflexivity. Qed.
Lemma peak_cap_succ k s : peak_cap(S k)s=primitive_envelope(peak_cap k s).
Proof. reflexivity. Qed.
Lemma peak_cap_input k s : s<=peak_cap k s.
Proof. apply iterate_inflation,local_inflation. Qed.
Lemma peak_cap_input_mono k s t : s<=t -> peak_cap k s<=peak_cap k t.
Proof. apply iterate_mono,local_mono. Qed.
Lemma peak_cap_depth_mono k l s : k<=l -> peak_cap k s<=peak_cap l s.
Proof. apply iterate_steps,local_inflation. Qed.
Lemma peak_cap_mono k l s t : k<=l -> s<=t -> peak_cap k s<=peak_cap l t.
Proof. apply iterate_mono_both;[apply local_mono|apply local_inflation]. Qed.
Lemma peak_cap_shift k s : peak_cap k(primitive_envelope s)=peak_cap(S k)s.
Proof. unfold peak_cap;rewrite iterate_commute;reflexivity. Qed.
Lemma peak_cap_compose k l s : peak_cap k(peak_cap l s)=peak_cap(k+l)s.
Proof. apply iterate_add. Qed.
Lemma peak_cap_extend k l s t : t<=peak_cap l s -> peak_cap k t<=peak_cap(k+l)s.
Proof. intro H;rewrite <-peak_cap_compose;now apply peak_cap_input_mono. Qed.
Lemma peak_cap_successor k s : S(peak_cap k s)<=peak_cap(S k)s.
Proof. apply primitive_envelope_inflation. Qed.
Lemma peak_cap_cutoff k s : peak_cap k(S s)<=peak_cap(S k)s.
Proof.
 rewrite <-peak_cap_shift;apply peak_cap_input_mono,primitive_envelope_inflation.
Qed.

(** One local enlargement at a strict certificate child is absorbed by the
    parent's two units of depth. The final outer polynomial can cover fields
    and primitives after all child syntax has been bounded. *)
Lemma peak_cap_child j k s : j<k ->
 peak_cap(S(2*j))(primitive_envelope s)<=peak_cap(S(2*k))s.
Proof. intro H;rewrite peak_cap_shift;apply peak_cap_depth_mono;lia. Qed.
Lemma peak_cap_child_input j k s t : j<k -> t<=primitive_envelope s ->
 peak_cap(S(2*j))t<=peak_cap(S(2*k))s.
Proof.
 intros HJ HT;eapply Nat.le_trans;[apply peak_cap_input_mono;exact HT|].
 now apply peak_cap_child.
Qed.
Lemma peak_cap_two_local k s : 1<=k ->
 primitive_envelope(primitive_envelope s)<=peak_cap(S(2*k))s.
Proof.
 intro H;change(peak_cap 2 s<=peak_cap(S(2*k))s).
 apply peak_cap_depth_mono;lia.
Qed.

(** Scaling by four absorbs the polynomial's coefficient and successor. This
    yields a fixed-height elementary bound, not a tower whose height is k. *)
Lemma primitive_scaled_power s :
 4*S(primitive_envelope s)<=(4*S s)^5.
Proof.
 rewrite Nat.pow_mul_l;unfold primitive_envelope.
 change(4*(1+16*(S s)^5)<=1024*(S s)^5).
 pose proof(Nat.pow_nonzero(S s)5 ltac:(lia));nia.
Qed.

Theorem peak_cap_scaled_bound k s :
 4*S(peak_cap k s)<=(4*S s)^(5^k).
Proof.
 induction k as[|k IH].
 - cbn[peak_cap iterate Nat.pow];lia.
 - rewrite peak_cap_succ;eapply Nat.le_trans;[apply primitive_scaled_power|].
   rewrite(Nat.pow_succ_r' 5 k).
   replace(5*5^k)with(5^k*5)by lia.
   rewrite Nat.pow_mul_r;now apply Nat.pow_le_mono_l.
Qed.

Corollary peak_cap_power_bound k s : peak_cap k s<=(4*S s)^(5^k).
Proof. pose proof(peak_cap_scaled_bound k s);lia. Qed.

Lemma successor_power_two s : S s<=2^s.
Proof. induction s;[cbn;lia|rewrite Nat.pow_succ_r';lia]. Qed.
Lemma peak_base_power_two s : 4*S s<=2^(s+3).
Proof.
 pose proof(successor_power_two s);rewrite Nat.pow_add_r.
 change(4*S s<=2^s*8);lia.
Qed.
Lemma depth_power_two k : 5^k<=2^(3*k).
Proof. rewrite Nat.pow_mul_r;apply Nat.pow_le_mono_l;cbn;lia. Qed.

Theorem peak_cap_elementary k s : peak_cap k s<=2^(2^(s+3+3*k)).
Proof.
 eapply Nat.le_trans;[apply peak_cap_power_bound|].
 eapply Nat.le_trans with(m:=(2^(s+3))^(5^k)).
 - apply Nat.pow_le_mono_l,peak_base_power_two.
 - rewrite <-Nat.pow_mul_r;apply Nat.pow_le_mono_r;[lia|].
   rewrite Nat.pow_add_r;apply Nat.mul_le_mono.
   + pose proof(successor_power_two(s+3));lia.
   + apply depth_power_two.
Qed.

End PositiveNormalizationPeakEnvelope.
Print Assumptions PositiveNormalizationPeakEnvelope.peak_cap_child_input.
Print Assumptions PositiveNormalizationPeakEnvelope.peak_cap_two_local.
Print Assumptions PositiveNormalizationPeakEnvelope.peak_cap_scaled_bound.
Print Assumptions PositiveNormalizationPeakEnvelope.peak_cap_elementary.
