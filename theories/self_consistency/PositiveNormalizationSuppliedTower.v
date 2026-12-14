(** Numerical compatibility with a supplied base-two tower. L is an explicit
    binary-length lower-bound parameter, and N is finite-alphabet input size.
    Identifying the exact arithmetic proof codec/domain remains a separate
    interpretation obligation; no total internal tower function is assumed. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.

Module PositiveNormalizationSuppliedTower.
Definition cubic_height a b N:=a*(S N)^3+b.
Definition length_threshold a b:=16+4*(8*a+b).

Lemma fourth_power_exponential n:16<=n ->n^4<=2^n.
Proof.
 intro H;replace n with(16+(n-16))by lia;clear H.
 generalize(n-16);clear n;intro k;induction k.
 - change(65536<=65536);lia.
 - replace(16+S k)with(S(16+k))by lia;rewrite(Nat.pow_succ_r' 2(16+k)).
   assert(HPoly:(S(16+k))^4<=2*(16+k)^4)by(cbn[Nat.pow];nia).
   lia.
Qed.

Lemma cubic_height_mono a b n m:n<=m ->cubic_height a b n<=cubic_height a b m.
Proof.
 intro H;unfold cubic_height;apply Nat.add_le_mono_r, Nat.mul_le_mono_l, Nat.pow_le_mono_l;lia.
Qed.

Theorem eventual_cubic_height a b N L p:
 N<=L ->length_threshold a b<=L ->2^(L-1)<=p ->
 cubic_height a b N<=p/2.
Proof.
 intros HNL HThreshold HLength.
 assert(H16:16<=L)by(unfold length_threshold in HThreshold;lia).
 assert(HCoef:4*(8*a+b)<=L)by(unfold length_threshold in HThreshold;lia).
 pose proof(fourth_power_exponential L H16)as HExp.
 assert(HN:S N<=2*L)by lia.
 pose proof(Nat.pow_le_mono_l _ _ 3 HN)as HCube.
 assert(HP:4*cubic_height a b N<=L^4).
 { unfold cubic_height;cbn[Nat.pow]in *;nia. }
 assert(HE:2^L=2*2^(L-1)).
 { replace L with(S(L-1))at 1 by lia;apply Nat.pow_succ_r'. }
 apply Nat.div_le_lower_bound;lia.
Qed.

Theorem supplied_tower_bounds a b N L p R B:
 R<=tower(cubic_height a b N)2 ->N<=L ->length_threshold a b<=L ->
 2^(L-1)<=p ->tower(p/2)2<=B ->R<=B.
Proof.
 intros HR HN HT HL HB;eapply Nat.le_trans;[exact HR|].
 eapply Nat.le_trans;[apply tower_height_monotone;eapply eventual_cubic_height;eassumption|exact HB].
Qed.

Theorem finite_length_bound a b N L R:
 R<=tower(cubic_height a b N)2 ->N<=L ->L<length_threshold a b ->
 R<=tower(cubic_height a b(length_threshold a b))2.
Proof.
 intros HR HN HL;eapply Nat.le_trans;[exact HR|].
 apply tower_height_monotone,cubic_height_mono;lia.
Qed.
End PositiveNormalizationSuppliedTower.
Print Assumptions PositiveNormalizationSuppliedTower.eventual_cubic_height.
Print Assumptions PositiveNormalizationSuppliedTower.supplied_tower_bounds.
Print Assumptions PositiveNormalizationSuppliedTower.finite_length_bound.
