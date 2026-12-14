(** Returned certificate-code bounds for stage-one substitution. These cover
    every raw input and binder cutoff, with zero size for None. A callback
    consumes returned child certificates; its children's accumulated histories
    are not inputs to this bound. No checking or original typing is required.
    Terms, execution histories, native witnesses and runtime are not bounded. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationStratified PositiveNormalizationSubstitutionBounds
  PositiveNormalizationOutputBounds.

Module PositiveNormalizationSubstitutionOutput.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
  PositiveNormalizationOutputBounds.PositiveNormalizationOutputBounds.

Lemma power_positive B a : 1 <= B -> 1 <= B^a.
Proof. intro H; pose proof (Nat.pow_nonzero B a ltac:(lia)); lia. Qed.

Lemma power_unary B a x : 4 <= B -> x <= B^a -> 2+x <= B^(2+a).
Proof.
  intros HB HX; pose proof (power_positive B a ltac:(lia)).
  eapply Nat.le_trans with (m:=4*B^a); [nia|].
  rewrite Nat.pow_add_r; apply Nat.mul_le_mono_r; cbn [Nat.pow]; nia.
Qed.

Lemma power_binary B a b x y : 4 <= B -> x <= B^a -> y <= B^b ->
  3+x+y <= B^(3+a+b).
Proof.
  intros HB HX HY; pose proof (power_positive B a ltac:(lia)).
  pose proof (power_positive B b ltac:(lia)).
  eapply Nat.le_trans with (m:=8*B^a*B^b); [nia|].
  repeat rewrite Nat.pow_add_r; apply Nat.mul_le_mono_r;
    apply Nat.mul_le_mono_r; cbn [Nat.pow]; nia.
Qed.

Lemma power_product B a b x y : 4 <= B -> x <= B^a -> y <= B^b ->
  4*x*y <= B^(3+a+b).
Proof.
  intros HB HX HY.
  eapply Nat.le_trans with (m:=4*B^a*B^b); [nia|].
  repeat rewrite Nat.pow_add_r; apply Nat.mul_le_mono_r;
    apply Nat.mul_le_mono_r; cbn [Nat.pow]; nia.
Qed.

Lemma replacement_base d : 4 <= 4*normal_size d.
Proof. pose proof (code_size_positive (encodeN d)); unfold normal_size; lia. Qed.

Theorem substitution_bilinear_callback (ap : AppWorker) :
  (forall n df (f u : Term nat n) du out, ap n df f u du = Some out ->
    normal_size out <= 4*normal_size df*normal_size du) ->
  (forall d m n (t : Term nat (S m+n)) (u : Term nat n) du out,
    subN_with ap d t u du = Some out ->
    normal_size out <= (4*normal_size du)^normal_size d) /\
  (forall d m n (t : Term nat (S m+n)) (u : Term nat n) du out,
    subA_with ap d t u du = Some out ->
    atomic_result_size out <= (4*normal_size du)^atomic_size d) /\
  (forall d m n (t : Term nat (S m+n)) (u : Term nat n) du out,
    subW_with ap d t u du = Some out ->
    step_size out <= (4*normal_size du)^step_size d).
Proof.
  intro HAP; apply certificates_induction.
  - intros a IH m n t u du out HO.
    cbn [subN_with] in HO.
    destruct (subA_with ap a t u du) as [[a'|q]|] eqn:E; try discriminate;
      inversion HO; subst out; specialize (IH m n t u du _ E).
    + change (2+atomic_size a' <= (4*normal_size du)^(2+atomic_size a)).
      apply power_unary; [apply replacement_base|exact IH].
    + change (normal_size q <= (4*normal_size du)^(2+atomic_size a)).
      cbn [atomic_result_size] in IH.
      eapply Nat.le_trans; [|apply power_unary; [apply replacement_base|exact IH]]; lia.
  - intros da IHA db IHB m n t u du out HO.
    destruct t; try discriminate; cbn [subN_with] in HO.
    destruct (subN_with ap da t1 u du) as [da'|] eqn:EA; try discriminate.
    destruct (@subN_with ap db (S m) n t2 u du) as [db'|] eqn:EB; try discriminate.
    inversion HO; subst out.
    change (3+normal_size da'+normal_size db' <=
      (4*normal_size du)^(3+normal_size da+normal_size db)).
    apply power_binary; [apply replacement_base|exact (IHA _ _ _ _ _ _ EA)|exact (IHB _ _ _ _ _ _ EB)].
  - intros w IHW q IHQ m n t u du out HO.
    cbn [subN_with] in HO.
    destruct (witness_target t w) as [v|] eqn:ET; try discriminate.
    destruct (subW_with ap w t u du) as [w'|] eqn:EW; try discriminate.
    destruct (subN_with ap q v u du) as [q'|] eqn:EQ; try discriminate.
    inversion HO; subst out.
    change (3+step_size w'+normal_size q' <=
      (4*normal_size du)^(3+step_size w+normal_size q)).
    apply power_binary; [apply replacement_base|exact (IHW _ _ _ _ _ _ EW)|exact (IHQ _ _ _ _ _ _ EQ)].
  - intros m n t u du out HO; destruct t; try discriminate; inversion HO; subst out.
    change (1 <= (4*normal_size du)^1).
    apply power_positive; pose proof (replacement_base du); lia.
  - intros m n t u du out HO; destruct t; try discriminate; cbn [subA_with] in HO.
    destruct (cut_variable m n f); inversion HO; subst out;
      cbn [atomic_result_size atomic_size encodeA code_size Nat.pow];
      pose proof (replacement_base du); lia.
  - intros da IHA db IHB m n t u du out HO.
    destruct t; try discriminate; cbn [subA_with] in HO.
    destruct (subN_with ap da t1 u du) as [da'|] eqn:EA; try discriminate.
    destruct (@subN_with ap db (S m) n t2 u du) as [db'|] eqn:EB; try discriminate.
    inversion HO; subst out.
    change (3+normal_size da'+normal_size db' <=
      (4*normal_size du)^(3+normal_size da+normal_size db)).
    apply power_binary; [apply replacement_base|exact (IHA _ _ _ _ _ _ EA)|exact (IHB _ _ _ _ _ _ EB)].
  - intros df IHF dx IHX m n t u du out HO.
    destruct t; try discriminate; cbn [subA_with] in HO.
    destruct (subA_with ap df t1 u du) as [[a'|q]|] eqn:EF; try discriminate;
      destruct (subN_with ap dx t2 u du) as [dx'|] eqn:EX; try discriminate.
    + inversion HO; subst out.
      change (3+atomic_size a'+normal_size dx' <=
        (4*normal_size du)^(3+atomic_size df+normal_size dx)).
      apply power_binary; [apply replacement_base|exact (IHF _ _ _ _ _ _ EF)|exact (IHX _ _ _ _ _ _ EX)].
    + destruct (ap (m+n) q (t1 ◁ᵢ u) (t2 ◁ᵢ u) dx') as [q'|] eqn:EQ;
        try discriminate; inversion HO; subst out.
      change (normal_size q' <= (4*normal_size du)^(3+atomic_size df+normal_size dx)).
      eapply Nat.le_trans; [exact (HAP _ _ _ _ _ _ EQ)|].
      apply power_product; [apply replacement_base|exact (IHF _ _ _ _ _ _ EF)|exact (IHX _ _ _ _ _ _ EX)].
  - intros da IHA dx IHX m n t u du out HO.
    destruct t; try discriminate; destruct t1; try discriminate; cbn [subW_with] in HO.
    destruct (subN_with ap da t1_1 u du) as [da'|] eqn:EA; try discriminate.
    destruct (subN_with ap dx t2 u du) as [dx'|] eqn:EX; try discriminate.
    inversion HO; subst out.
    change (3+normal_size da'+normal_size dx' <=
      (4*normal_size du)^(3+normal_size da+normal_size dx)).
    apply power_binary; [apply replacement_base|exact (IHA _ _ _ _ _ _ EA)|exact (IHX _ _ _ _ _ _ EX)].
  - intros w IH m n t u du out HO.
    destruct t; try discriminate; cbn [subW_with] in HO.
    destruct (subW_with ap w t1 u du) as [w'|] eqn:EW; try discriminate.
    inversion HO; subst out.
    change (2+step_size w' <= (4*normal_size du)^(2+step_size w)).
    apply power_unary; [apply replacement_base|exact (IH _ _ _ _ _ _ EW)].
Qed.

Theorem substitution_one_certificate_bounds :
  (forall d m n (t : Term nat (S m+n)) (u : Term nat n) du out,
    substitute_at 1 m n d t u du = Some out ->
    normal_size out <= (4*normal_size du)^normal_size d) /\
  (forall d m n (t : Term nat (S m+n)) (u : Term nat n) du out,
    subA_with (apply_at 1) d t u du = Some out ->
    atomic_result_size out <= (4*normal_size du)^atomic_size d) /\
  (forall d m n (t : Term nat (S m+n)) (u : Term nat n) du out,
    subW_with (apply_at 1) d t u du = Some out ->
    step_size out <= (4*normal_size du)^step_size d).
Proof.
  apply substitution_bilinear_callback; intros n df f u du out H.
  exact (application_one_certificate_bound df n f u du out H).
Qed.

Theorem substitution_one_result_bounds :
  (forall d m n (t : Term nat (S m+n)) (u : Term nat n) du,
    result_size normal_size (substitute_at 1 m n d t u du) <=
      (4*normal_size du)^normal_size d) /\
  (forall d m n (t : Term nat (S m+n)) (u : Term nat n) du,
    result_size atomic_result_size (subA_with (apply_at 1) d t u du) <=
      (4*normal_size du)^atomic_size d) /\
  (forall d m n (t : Term nat (S m+n)) (u : Term nat n) du,
    result_size step_size (subW_with (apply_at 1) d t u du) <=
      (4*normal_size du)^step_size d).
Proof.
  destruct substitution_one_certificate_bounds as [HN [HA HW]]; repeat split; intros.
  - destruct (substitute_at 1 m n d t u du) eqn:E; cbn [result_size]; [eapply HN;exact E|lia].
  - destruct (subA_with (apply_at 1) d t u du) eqn:E; cbn [result_size]; [eapply HA;exact E|lia].
  - destruct (subW_with (apply_at 1) d t u du) eqn:E; cbn [result_size]; [eapply HW;exact E|lia].
Qed.

End PositiveNormalizationSubstitutionOutput.
Print Assumptions PositiveNormalizationSubstitutionOutput.substitution_bilinear_callback.
Print Assumptions PositiveNormalizationSubstitutionOutput.substitution_one_certificate_bounds.
Print Assumptions PositiveNormalizationSubstitutionOutput.substitution_one_result_bounds.
