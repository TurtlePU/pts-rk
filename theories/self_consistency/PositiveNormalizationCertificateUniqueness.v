(** Accepted positive certificates are canonical for their literal annotated
    subject. This is a checker property on arbitrary raw inputs; it neither
    assumes typing nor supplies a quantitative normalization bound. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates.

Module PositiveNormalizationCertificateUniqueness.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates.

Lemma atomic_lambda_false n (A : Term nat n) b a :
  checkA (lam A b) a = false.
Proof. destruct a; reflexivity. Qed.

Lemma lambda_target_none n (A : Term nat n) b w :
  witness_target (lam A b) w = None.
Proof. destruct w; reflexivity. Qed.

Lemma atomic_target_none a : forall n (t : Term nat n) w,
  checkA t a = true -> witness_target t w = None.
Proof.
  induction a as [| |da db |df IH dx]; intros n t w H;
    destruct t; try discriminate.
  - destruct w; reflexivity.
  - destruct w; reflexivity.
  - destruct w; reflexivity.
  - apply andb_true_iff in H as [HF HX].
    destruct w as [da du | w]; cbn [witness_target].
    + destruct t1; try reflexivity.
      rewrite atomic_lambda_false in HF. discriminate.
    + now rewrite (IH _ _ w HF).
Qed.

Theorem accepted_certificates_unique :
  (forall d n (t : Term nat n) e,
    checkN t d = true -> checkN t e = true -> d = e) /\
  (forall d n (t : Term nat n) e,
    checkA t d = true -> checkA t e = true -> d = e) /\
  (forall d n (t : Term nat n) e,
    checkW t d = true -> checkW t e = true -> d = e).
Proof.
  apply certificates_induction.
  - intros a IH n t e H HE. destruct e as [a' |da db |w q].
    + f_equal. exact (IH _ _ _ H HE).
    + destruct t; try discriminate HE.
      change (checkA (lam t1 t2) a = true) in H.
      rewrite atomic_lambda_false in H. discriminate.
    + cbn [checkN] in HE. rewrite (atomic_target_none a _ t w H) in HE.
      discriminate.
  - intros da IHA db IHB n t e H HE.
    destruct t; try discriminate H.
    apply andb_true_iff in H as [HA HB].
    destruct e as [a |da' db' |w q].
    + change (checkA (lam t1 t2) a = true) in HE.
      rewrite atomic_lambda_false in HE. discriminate.
    + apply andb_true_iff in HE as [HA' HB'].
      f_equal; [exact (IHA _ _ _ HA HA') | exact (IHB _ _ _ HB HB')].
    + cbn [checkN] in HE. rewrite lambda_target_none in HE. discriminate.
  - intros w IHW q IHQ n t e H HE.
    cbn [checkN] in H.
    destruct (witness_target t w) as [v|] eqn:ET; try discriminate.
    apply andb_true_iff in H as [HW HQ].
    destruct e as [a |da db |w' q'].
    + change (checkA t a = true) in HE.
      rewrite (atomic_target_none a _ t w HE) in ET. discriminate.
    + destruct t; try discriminate HE.
      rewrite lambda_target_none in ET. discriminate.
    + cbn [checkN] in HE.
      destruct (witness_target t w') as [v'|] eqn:ET'; try discriminate.
      apply andb_true_iff in HE as [HW' HQ'].
      assert (EW : w = w') by exact (IHW _ _ _ HW HW').
      subst w'. rewrite ET in ET'. injection ET' as EV. subst v'.
      f_equal. exact (IHQ _ _ _ HQ HQ').
  - intros n t e H HE. destruct t; try discriminate H.
    destruct e; try discriminate HE; reflexivity.
  - intros n t e H HE. destruct t; try discriminate H.
    destruct e; try discriminate HE; reflexivity.
  - intros da IHA db IHB n t e H HE.
    destruct t; try discriminate H. destruct e; try discriminate HE.
    apply andb_true_iff in H as [HA HB], HE as [HA' HB'].
    f_equal; [exact (IHA _ _ _ HA HA') | exact (IHB _ _ _ HB HB')].
  - intros df IHF dx IHX n t e H HE.
    destruct t; try discriminate H. destruct e; try discriminate HE.
    apply andb_true_iff in H as [HF HX], HE as [HF' HX'].
    f_equal; [exact (IHF _ _ _ HF HF') | exact (IHX _ _ _ HX HX')].
  - intros da IHA du IHU n t e H HE.
    destruct t; try discriminate H. destruct t1; try discriminate H.
    destruct e as [da' du' |w].
    + apply andb_true_iff in H as [HA HU], HE as [HA' HU'].
      f_equal; [exact (IHA _ _ _ HA HA') | exact (IHU _ _ _ HU HU')].
    + destruct w; discriminate HE.
  - intros w IH n t e H HE.
    destruct t; try discriminate H. destruct e as [da du |w'].
    + destruct t1; try discriminate HE. destruct w; discriminate H.
    + f_equal. exact (IH _ _ _ H HE).
Qed.

Corollary accepted_normal_unique n (t : Term nat n) d e :
  checkN t d = true -> checkN t e = true -> d = e.
Proof. exact (proj1 accepted_certificates_unique d n t e). Qed.

Corollary accepted_atomic_unique n (t : Term nat n) d e :
  checkA t d = true -> checkA t e = true -> d = e.
Proof. exact (proj1 (proj2 accepted_certificates_unique) d n t e). Qed.

Corollary accepted_step_unique n (t : Term nat n) d e :
  checkW t d = true -> checkW t e = true -> d = e.
Proof. exact (proj2 (proj2 accepted_certificates_unique) d n t e). Qed.

End PositiveNormalizationCertificateUniqueness.
Print Assumptions PositiveNormalizationCertificateUniqueness.accepted_certificates_unique.
Print Assumptions PositiveNormalizationCertificateUniqueness.accepted_normal_unique.
Print Assumptions PositiveNormalizationCertificateUniqueness.accepted_atomic_unique.
Print Assumptions PositiveNormalizationCertificateUniqueness.accepted_step_unique.
