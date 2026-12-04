(** Successful executions of the ACTUAL stratified partial workers preserve
    positive certificate checking. No source typing, well-formedness or
    classifier-rank premise is needed for this safety statement. Those original
    premises are used by the separate success/admission theorem, not here.
    The two intermediate callback laws are discharged for every concrete
    stage by induction on the existing worker construction. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationStratified.

Module PositiveNormalizationPartialSoundness.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates.
Import PositiveNormalizationStratified.PositiveNormalizationStratified.

Definition ApplicationSafe (ap : AppWorker) : Prop :=
  forall n df (f u : Term nat n) du d,
  checkN f df = true -> checkN u du = true ->
  ap n df f u du = Some d -> checkN (app f u) d = true.

Definition NormalSafe (sb : SubWorker) (d : NCert) : Prop :=
  forall m n (t : Term nat (S m + n)) (u : Term nat n) du d',
  checkN t d = true -> checkN u du = true ->
  sb m n d t u du = Some d' -> checkN (t ◁ᵢ u) d' = true.
Definition SubstitutionSafe (sb : SubWorker) : Prop :=
  forall d, NormalSafe sb d.

Definition AtomicSafe (ap : AppWorker) (d : ACert) : Prop :=
  forall m n (t : Term nat (S m + n)) (u : Term nat n) du d',
  checkA t d = true -> checkN u du = true ->
  subA_with ap d t u du = Some d' ->
  match d' with
  | inl a => checkA (t ◁ᵢ u) a = true
  | inr q => checkN (t ◁ᵢ u) q = true
  end.

Definition StepSafe (ap : AppWorker) (d : WCert) : Prop :=
  forall m n (t : Term nat (S m + n)) (u : Term nat n) du d',
  checkW t d = true -> checkN u du = true ->
  subW_with ap d t u du = Some d' -> checkW (t ◁ᵢ u) d' = true.

Theorem substitution_with_safe ap : ApplicationSafe ap ->
  (forall d, NormalSafe (sub_worker ap) d) /\
  (forall d, AtomicSafe ap d) /\
  (forall d, StepSafe ap d).
Proof.
  intro HAP. apply certificates_induction;
    unfold NormalSafe, AtomicSafe, StepSafe, sub_worker.
  - intros a IH m n t u du d' HC HU HO.
    cbn [subN_with] in HO.
    destruct (subA_with ap a t u du) as [[a' | q] |] eqn:E; try discriminate;
      inversion HO; subst d'; cbn [forget_atomic checkN].
    + exact (IH m n t u du (inl a') HC HU E).
    + exact (IH m n t u du (inr q) HC HU E).
  - intros da IHA db IHB m n t u du d' HC HU HO.
    destruct t; try discriminate. apply andb_true_iff in HC as [HA HB].
    cbn [subN_with] in HO.
    destruct (subN_with ap da t1 u du) as [da' |] eqn:EA; try discriminate.
    destruct (@subN_with ap db (S m) n t2 u du) as [db' |] eqn:EB; try discriminate.
    inversion HO; subst d'.
    change (checkN (t1 ◁ᵢ u) da' && checkN (t2 ◁ᵢ u) db' = true).
    apply andb_true_iff. split; [eapply IHA | eapply IHB]; eauto.
  - intros w IHW q IH m n t u du d' HC HU HO.
    cbn [checkN] in HC. cbn [subN_with] in HO.
    destruct (witness_target t w) as [v |] eqn:ET; try discriminate.
    apply andb_true_iff in HC as [HW HQ].
    destruct (subW_with ap w t u du) as [w' |] eqn:EW; try discriminate.
    destruct (subN_with ap q v u du) as [q' |] eqn:EQ; try discriminate.
    inversion HO; subst d'. cbn [checkN].
    rewrite (witness_target_sub_with ap w m n t u du w' EW), ET.
    cbn [option_map]. apply andb_true_iff. split; [eapply IHW | eapply IH]; eauto.
  - intros m n t u du d' HC HU HO.
    destruct t; try discriminate. inversion HO; reflexivity.
  - intros m n t u du d' HC HU HO.
    destruct t; try discriminate. cbn [subA_with] in HO.
    destruct (cut_variable m n f) as [i |] eqn:EI; inversion HO; subst d'.
    + rewrite (cut_variable_unselected m n f i u EI). reflexivity.
    + apply cut_variable_selected in EI. subst f. rewrite selected_substitution.
      rewrite (proj1 checks_rename du n (m+n) up u). exact HU.
  - intros da IHA db IHB m n t u du d' HC HU HO.
    destruct t; try discriminate. apply andb_true_iff in HC as [HA HB].
    cbn [subA_with] in HO.
    destruct (subN_with ap da t1 u du) as [da' |] eqn:EA; try discriminate.
    destruct (@subN_with ap db (S m) n t2 u du) as [db' |] eqn:EB; try discriminate.
    inversion HO; subst d'.
    change (checkN (t1 ◁ᵢ u) da' && checkN (t2 ◁ᵢ u) db' = true).
    apply andb_true_iff. split; [eapply IHA | eapply IHB]; eauto.
  - intros df IHF dx IHX m n t u du d' HC HU HO.
    destruct t; try discriminate. apply andb_true_iff in HC as [HF HX].
    cbn [subA_with] in HO.
    destruct (subA_with ap df t1 u du) as [[df' | q] |] eqn:EF; try discriminate;
      destruct (subN_with ap dx t2 u du) as [dx' |] eqn:EX; try discriminate.
    + inversion HO; subst d'.
      change (checkA (t1 ◁ᵢ u) df' && checkN (t2 ◁ᵢ u) dx' = true).
      apply andb_true_iff. split.
      * exact (IHF m n t1 u du (inl df') HF HU EF).
      * eapply IHX; eauto.
    + destruct (ap (m+n) q (t1 ◁ᵢ u) (t2 ◁ᵢ u) dx') as [q' |] eqn:EQ;
        try discriminate. inversion HO; subst d'.
      eapply HAP; [exact (IHF m n t1 u du (inr q) HF HU EF) | | exact EQ].
      eapply IHX; eauto.
  - intros da IHA dx IHX m n t u du d' HC HU HO.
    destruct t; try discriminate. destruct t1; try discriminate.
    apply andb_true_iff in HC as [HA HX]. cbn [subW_with] in HO.
    destruct (subN_with ap da t1_1 u du) as [da' |] eqn:EA; try discriminate.
    destruct (subN_with ap dx t2 u du) as [dx' |] eqn:EX; try discriminate.
    inversion HO; subst d'.
    change (checkN (t1_1 ◁ᵢ u) da' && checkN (t2 ◁ᵢ u) dx' = true).
    apply andb_true_iff. split; [eapply IHA | eapply IHX]; eauto.
  - intros w IH m n t u du d' HC HU HO.
    destruct t; try discriminate. cbn [subW_with] in HO.
    destruct (subW_with ap w t1 u du) as [w' |] eqn:EW; try discriminate.
    inversion HO; subst d'. exact (IH m n t1 u du w' HC HU EW).
Qed.

Theorem application_with_safe sb : SubstitutionSafe sb -> ApplicationSafe (app_worker sb).
Proof.
  intros HS n df. revert n.
  induction df as [a | da IHA db IHB | w q IH]; intros n f u du d HC HU HO.
  - inversion HO; subst d.
    change (checkA f a && checkN u du = true). apply andb_true_iff; auto.
  - destruct f; try discriminate. apply andb_true_iff in HC as [HA HB].
    cbn [app_worker app_with] in HO.
    destruct (sb 0 n db f2 u du) as [q |] eqn:EQ; try discriminate.
    inversion HO; subst d.
    change (checkN f1 da && checkN u du && checkN (subst f2 u) q = true).
    apply andb_true_iff. split; [apply andb_true_iff; auto |].
    exact (HS db 0 n f2 u du q HB HU EQ).
  - cbn [checkN] in HC. cbn [app_worker app_with] in HO.
    destruct (witness_target f w) as [g |] eqn:ET; try discriminate.
    apply andb_true_iff in HC as [HW HQ].
    destruct (app_with sb q g u du) as [q' |] eqn:EQ; try discriminate.
    inversion HO; subst d. cbn [checkN witness_target]. rewrite ET.
    cbn [option_map checkW]. apply andb_true_iff. split; [exact HW |].
    exact (IH n g u du q' HQ HU EQ).
Qed.

Lemma reject_app_safe : ApplicationSafe reject_app.
Proof. intros n df f u du d HC HU HO. discriminate HO. Qed.

Theorem workers_safe r :
  ApplicationSafe (fst (workers r)) /\ SubstitutionSafe (snd (workers r)).
Proof.
  induction r as [|r [HA HS]].
  - split; [exact reject_app_safe |].
    exact (proj1 (substitution_with_safe reject_app reject_app_safe)).
  - pose proof (application_with_safe (snd (workers r)) HS) as H.
    split; [exact H |]. exact (proj1 (substitution_with_safe _ H)).
Qed.

Corollary apply_at_safe r : ApplicationSafe (apply_at r).
Proof. exact (proj1 (workers_safe r)). Qed.
Corollary substitute_at_safe r : SubstitutionSafe (substitute_at r).
Proof. exact (proj2 (workers_safe r)). Qed.

End PositiveNormalizationPartialSoundness.
Print Assumptions PositiveNormalizationPartialSoundness.substitution_with_safe.
Print Assumptions PositiveNormalizationPartialSoundness.application_with_safe.
Print Assumptions PositiveNormalizationPartialSoundness.workers_safe.
Print Assumptions PositiveNormalizationPartialSoundness.apply_at_safe.
Print Assumptions PositiveNormalizationPartialSoundness.substitute_at_safe.
