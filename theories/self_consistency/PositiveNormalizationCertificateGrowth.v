(** Successful literal workers retain enough certificate data to pay for
    their input certificates. These lower bounds hold on raw inputs at every
    stage; no typing or accepted-checker premise is used. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationStratified PositiveNormalizationSubstitutionBounds.

Module PositiveNormalizationCertificateGrowth.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds.

Definition ApplicationInflates (ap : AppWorker) :=
  forall n df f u du out, ap n df f u du = Some out ->
    normal_size df + normal_size du + 3 <= normal_size out.
Definition SubstitutionInflates (sb : SubWorker) :=
  forall m n d t u du out, sb m n d t u du = Some out ->
    normal_size d <= normal_size out.
Definition AtomicInflates d out :=
  match out with
  | inl a => atomic_size d <= atomic_size a
  | inr q => atomic_size d + 2 <= normal_size q
  end.

Lemma normal_size_minimum d : 3 <= normal_size d.
Proof.
  destruct d as [a|da db|w q]; cbn [normal_size encodeN code_size].
  - pose proof (code_size_positive (encodeA a)); lia.
  - pose proof (code_size_positive (encodeN da));
      pose proof (code_size_positive (encodeN db)); lia.
  - pose proof (code_size_positive (encodeW w));
      pose proof (code_size_positive (encodeN q)); lia.
Qed.

Theorem substitution_inflation ap : ApplicationInflates ap ->
  (forall d m n t u du out, @subN_with ap d m n t u du = Some out ->
    normal_size d <= normal_size out) /\
  (forall d m n t u du out, @subA_with ap d m n t u du = Some out ->
    AtomicInflates d out) /\
  (forall d m n t u du out, @subW_with ap d m n t u du = Some out ->
    step_size d <= step_size out).
Proof.
  intro HA; apply certificates_induction.
  - intros a IH m n t u du out H; cbn [subN_with] in H.
    destruct (subA_with ap a t u du) as [[a'|q]|] eqn:E; try discriminate;
      inversion H; subst out; specialize (IH m n t u du _ E).
    + change (2+atomic_size a <= 2+atomic_size a'). cbn [AtomicInflates] in IH; lia.
    + change (2+atomic_size a <= normal_size q). cbn [AtomicInflates] in IH; lia.
  - intros da IHA db IHB m n t u du out H.
    destruct t; try discriminate H; cbn [subN_with] in H.
    destruct (subN_with ap da t1 u du) as [a'|] eqn:EA; try discriminate.
    destruct (@subN_with ap db (S m) n t2 u du) as [b'|] eqn:EB; try discriminate.
    inversion H; subst out.
    change (3+normal_size da+normal_size db <= 3+normal_size a'+normal_size b').
    pose proof (IHA _ _ _ _ _ _ EA); pose proof (IHB _ _ _ _ _ _ EB); lia.
  - intros w IHW q IHQ m n t u du out H; cbn [subN_with] in H.
    destruct (witness_target t w) as [v|] eqn:EV; try discriminate.
    destruct (subW_with ap w t u du) as [w'|] eqn:EW; try discriminate.
    destruct (subN_with ap q v u du) as [q'|] eqn:EQ; try discriminate.
    inversion H; subst out.
    change (3+step_size w+normal_size q <= 3+step_size w'+normal_size q').
    pose proof (IHW _ _ _ _ _ _ EW); pose proof (IHQ _ _ _ _ _ _ EQ); lia.
  - intros m n t u du out H; destruct t; try discriminate H;
      inversion H; subst out; cbn [AtomicInflates]; lia.
  - intros m n t u du out H; destruct t; try discriminate H; cbn [subA_with] in H.
    destruct (cut_variable m n f); inversion H; subst out; cbn [AtomicInflates].
    + lia.
    + exact (normal_size_minimum du).
  - intros da IHA db IHB m n t u du out H.
    destruct t; try discriminate H; cbn [subA_with] in H.
    destruct (subN_with ap da t1 u du) as [a'|] eqn:EA; try discriminate.
    destruct (@subN_with ap db (S m) n t2 u du) as [b'|] eqn:EB; try discriminate.
    inversion H; subst out.
    change (3+normal_size da+normal_size db <= 3+normal_size a'+normal_size b').
    pose proof (IHA _ _ _ _ _ _ EA); pose proof (IHB _ _ _ _ _ _ EB); lia.
  - intros df IHF dx IHX m n t u du out H.
    destruct t; try discriminate H; cbn [subA_with] in H.
    destruct (subA_with ap df t1 u du) as [[a'|q]|] eqn:EF; try discriminate;
      destruct (subN_with ap dx t2 u du) as [x'|] eqn:EX; try discriminate.
    + inversion H; subst out.
      change (3+atomic_size df+normal_size dx <= 3+atomic_size a'+normal_size x').
      pose proof (IHF _ _ _ _ _ _ EF); pose proof (IHX _ _ _ _ _ _ EX).
      cbn [AtomicInflates] in *; lia.
    + destruct (ap (m+n) q (t1 ◁ᵢ u) (t2 ◁ᵢ u) x') as [q'|] eqn:EQ;
        try discriminate; inversion H; subst out.
      change (3+atomic_size df+normal_size dx+2 <= normal_size q').
      pose proof (IHF _ _ _ _ _ _ EF); pose proof (IHX _ _ _ _ _ _ EX).
      pose proof (HA _ _ _ _ _ _ EQ). cbn [AtomicInflates] in *; lia.
  - intros da IHA dx IHX m n t u du out H.
    destruct t; try discriminate H; destruct t1; try discriminate H;
      cbn [subW_with] in H.
    destruct (subN_with ap da t1_1 u du) as [a'|] eqn:EA; try discriminate.
    destruct (subN_with ap dx t2 u du) as [x'|] eqn:EX; try discriminate.
    inversion H; subst out.
    change (3+normal_size da+normal_size dx <= 3+normal_size a'+normal_size x').
    pose proof (IHA _ _ _ _ _ _ EA); pose proof (IHX _ _ _ _ _ _ EX); lia.
  - intros w IH m n t u du out H.
    destruct t; try discriminate H; cbn [subW_with] in H.
    destruct (subW_with ap w t1 u du) as [w'|] eqn:E; try discriminate.
    inversion H; subst out. change (2+step_size w <= 2+step_size w').
    pose proof (IH _ _ _ _ _ _ E); lia.
Qed.

Theorem application_inflation sb : SubstitutionInflates sb ->
  ApplicationInflates (app_worker sb).
Proof.
  intros HS n df; unfold app_worker.
  induction df as [a|da IHA db IHB|w q IH]; intros f u du out H;
    cbn [app_with] in H.
  - inversion H; subst out.
    change (2+atomic_size a+normal_size du+3 <= 5+atomic_size a+normal_size du). lia.
  - destruct f; try discriminate H.
    destruct (sb 0 n db f2 u du) as [q|] eqn:E; try discriminate.
    inversion H; subst out.
    change (3+normal_size da+normal_size db+normal_size du+3 <=
      6+normal_size da+normal_size du+normal_size q).
    pose proof (HS _ _ _ _ _ _ _ E); lia.
  - destruct (witness_target f w) as [g|]; try discriminate.
    destruct (app_with sb q g u du) as [q'|] eqn:E; try discriminate.
    inversion H; subst out.
    change (3+step_size w+normal_size q+normal_size du+3 <=
      5+step_size w+normal_size q').
    pose proof (IH _ _ _ _ E); lia.
Qed.

Theorem workers_inflation stage :
  ApplicationInflates (apply_at stage) /\ SubstitutionInflates (substitute_at stage).
Proof.
  induction stage as [|stage [HA HS]].
  - assert (HR : ApplicationInflates reject_app) by (intros n d f u du out H; discriminate H).
    split; [exact HR|].
    intros m n d t u du out H. exact (proj1 (substitution_inflation reject_app HR) d m n t u du out H).
  - assert (HN : ApplicationInflates (apply_at (S stage))).
    { apply application_inflation. exact HS. }
    split; [exact HN|].
    intros m n d t u du out H.
    exact (proj1 (substitution_inflation (apply_at (S stage)) HN) d m n t u du out H).
Qed.

Corollary substitution_all_inflation stage :
  (forall d m n t u du out, substitute_at stage m n d t u du = Some out ->
    normal_size d <= normal_size out) /\
  (forall d m n t u du out, @subA_with (apply_at stage) d m n t u du = Some out ->
    AtomicInflates d out) /\
  (forall d m n t u du out, @subW_with (apply_at stage) d m n t u du = Some out ->
    step_size d <= step_size out).
Proof.
  split.
  - intros d m n t u du out H.
    exact (proj2 (workers_inflation stage) m n d t u du out H).
  - exact (proj2 (substitution_inflation _ (proj1 (workers_inflation stage)))).
Qed.

End PositiveNormalizationCertificateGrowth.
Print Assumptions PositiveNormalizationCertificateGrowth.substitution_inflation.
Print Assumptions PositiveNormalizationCertificateGrowth.application_inflation.
Print Assumptions PositiveNormalizationCertificateGrowth.workers_inflation.
Print Assumptions PositiveNormalizationCertificateGrowth.substitution_all_inflation.
