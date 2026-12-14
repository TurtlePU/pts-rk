(** Stage-two application returns a certificate bounded by a single power
    of its replacement-certificate size. Its expansion spine rewraps stored
    certificate fields and makes at most one stage-one substitution call.
    All raw terms and option outcomes are covered; no checking or typing is
    assumed. This is not a bound on syntax, histories, witnesses or runtime. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationStratified PositiveNormalizationSubstitutionBounds
  PositiveNormalizationSubstitutionOutput.

Module PositiveNormalizationApplicationOutput.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
  PositiveNormalizationSubstitutionOutput.PositiveNormalizationSubstitutionOutput.

Lemma power_dominates B a : 2 <= B -> a <= B^a.
Proof.
  intro HB; induction a; [cbn;lia|].
  rewrite Nat.pow_succ_r'; pose proof (power_positive B a ltac:(lia)); nia.
Qed.

Lemma atomic_application_power B a u : 4 <= B -> u <= B ->
  5+a+u <= B^(2+a).
Proof.
  intros HB HU; pose proof (power_dominates B a ltac:(lia)).
  pose proof (power_positive B a ltac:(lia)).
  eapply Nat.le_trans with (m:=(B+6)*B^a); [nia|].
  rewrite Nat.pow_add_r; apply Nat.mul_le_mono_r; cbn [Nat.pow]; nia.
Qed.

Lemma lambda_application_power B a b u x : 4 <= B -> u <= B -> x <= B^b ->
  6+a+u+x <= B^(3+a+b).
Proof.
  intros HB HU HX; pose proof (power_dominates B a ltac:(lia)).
  pose proof (power_positive B a ltac:(lia)).
  pose proof (power_positive B b ltac:(lia)).
  assert (HP : B^a <= B^a*B^b) by nia.
  assert (HQ : B^b <= B^a*B^b) by nia.
  assert (HOne : 1 <= B^a*B^b) by nia.
  pose proof (Nat.mul_le_mono_l _ _ (B+6) HOne).
  eapply Nat.le_trans with (m:=(B+8)*B^a*B^b); [nia|].
  repeat rewrite Nat.pow_add_r; apply Nat.mul_le_mono_r;
    apply Nat.mul_le_mono_r; cbn [Nat.pow]; nia.
Qed.

Theorem application_two_certificate_bound df : forall n (f u : Term nat n) du out,
  apply_at 2 n df f u du = Some out ->
  normal_size out <= (4*normal_size du)^normal_size df.
Proof.
  change (forall n (f u : Term nat n) du out,
    app_with (substitute_at 1) df f u du = Some out ->
    normal_size out <= (4*normal_size du)^normal_size df).
  induction df as [a|da IHA db IHB|w q IH]; intros n f u du out HO;
    cbn [app_with] in HO.
  - inversion HO; subst out.
    change (5+atomic_size a+normal_size du <= (4*normal_size du)^(2+atomic_size a)).
    apply atomic_application_power; [apply replacement_base|lia].
  - destruct f; try discriminate.
    destruct (substitute_at 1 0 n db f2 u du) as [d|] eqn:E;
      cbn [option_map] in HO; try discriminate; inversion HO; subst out.
    pose proof (proj1 substitution_one_certificate_bounds db 0 n f2 u du d E) as HD.
    change (6+normal_size da+normal_size du+normal_size d <=
      (4*normal_size du)^(3+normal_size da+normal_size db)).
    apply lambda_application_power; [apply replacement_base|lia|exact HD].
  - destruct (witness_target f w) as [g|] eqn:ET; try discriminate.
    destruct (app_with (substitute_at 1) q g u du) as [d|] eqn:ED;
      cbn [option_map] in HO; try discriminate; inversion HO; subst out.
    specialize (IH n g u du d ED).
    change (5+step_size w+normal_size d <=
      (4*normal_size du)^(3+step_size w+normal_size q)).
    eapply Nat.le_trans with (m:=6+step_size w+0+normal_size d); [lia|].
    apply lambda_application_power; [apply replacement_base|lia|exact IH].
Qed.

Theorem application_two_result_bound n df (f u : Term nat n) du :
  result_size normal_size (apply_at 2 n df f u du) <=
  (4*normal_size du)^normal_size df.
Proof.
  destruct (apply_at 2 n df f u du) as [out|] eqn:E; cbn [result_size];
    [exact (application_two_certificate_bound df n f u du out E)|lia].
Qed.

End PositiveNormalizationApplicationOutput.
Print Assumptions PositiveNormalizationApplicationOutput.application_two_certificate_bound.
Print Assumptions PositiveNormalizationApplicationOutput.application_two_result_bound.
