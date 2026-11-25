(** Renaming commutes with the actual partial normal-form operations, including
    failure. No typing, normalization or source-admission premise is needed. *)
From Stdlib Require Import Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import CertificateRenaming
  PositiveNormalizationReadbackWorkers NormalizationScriptWorkers NormalFormAlgebra.

Module NormalFormRenaming.
Import PositiveNormalizationReadbackWorkers.PositiveNormalizationReadbackWorkers
  NormalizationScriptWorkers.NormalizationScriptWorkers
  NormalFormAlgebra.NormalFormAlgebra.

Lemma replace_form_ext nf k (t : Term nat k) : forall n
  (sigma tau : Fin k -> Term nat n), (forall i,sigma i=tau i) ->
  replace_form nf t sigma=replace_form nf t tau.
Proof.
  induction t; intros m sigma tau H; cbn [replace_form]; try reflexivity.
  - rewrite (IHt1 _ _ _ H).
    assert (E : replace_form nf t2 (transpose sigma)=replace_form nf t2 (transpose tau)).
    { apply IHt2; intro i; dependent elimination i; cbn [transpose fin_match]; [reflexivity|now rewrite H]. }
    now rewrite E.
  - now rewrite H.
  - rewrite (IHt1 _ _ _ H).
    assert (E : replace_form nf t2 (transpose sigma)=replace_form nf t2 (transpose tau)).
    { apply IHt2; intro i; dependent elimination i; cbn [transpose fin_match]; [reflexivity|now rewrite H]. }
    now rewrite E.
  - now rewrite (IHt1 _ _ _ H),(IHt2 _ _ _ H).
Qed.

Lemma replace_form_input nf k (t : Term nat k) : forall l n
  (rho : Fin k -> Fin l) (sigma : Fin l -> Term nat n),
  replace_form nf (rename rho t) sigma=replace_form nf t (fun i=>sigma (rho i)).
Proof.
  induction t; intros dest_scope out_scope rho sigma; cbn [rename replace_form]; try reflexivity.
  - rewrite IHt1.
    assert (E : replace_form nf (rename (weak rho) t2) (transpose sigma)=
      replace_form nf t2 (transpose (fun i=>sigma (rho i)))).
    { rewrite IHt2; apply replace_form_ext; intro i; dependent elimination i; reflexivity. }
    now rewrite E.
  - rewrite IHt1.
    assert (E : replace_form nf (rename (weak rho) t2) (transpose sigma)=
      replace_form nf t2 (transpose (fun i=>sigma (rho i)))).
    { rewrite IHt2; apply replace_form_ext; intro i; dependent elimination i; reflexivity. }
    now rewrite E.
  - now rewrite IHt1,IHt2.
Qed.

Definition AppNatural (nf : FormApp) := forall k n (rho : Fin k -> Fin n) (f u : Term nat k),
  nf n (rename rho f) (rename rho u)=option_map (rename rho) (nf k f u).
Definition SubNatural (nf : FormSub) := forall k n (rho : Fin k -> Fin n)
  (t : Term nat (S k)) (u : Term nat k),
  nf 0 n (rename (weak rho) t) (rename rho u)=option_map (rename rho) (nf 0 k t u).

Theorem replace_form_output nf : AppNatural nf -> forall k (t : Term nat k)
  n m (sigma : Fin k -> Term nat n) (rho : Fin n -> Fin m),
  replace_form nf t (fun i=>rename rho (sigma i))=
    option_map (rename rho) (replace_form nf t sigma).
Proof.
  intros HN k t; induction t; intros input_scope output_scope sigma rho; cbn [replace_form]; try reflexivity.
  - rewrite IHt1.
    assert (E : replace_form nf t2 (transpose (fun i=>rename rho (sigma i)))=
      option_map (rename (weak rho)) (replace_form nf t2 (transpose sigma))).
    { transitivity (replace_form nf t2 (fun i=>rename (weak rho) (transpose sigma i))).
      - apply replace_form_ext; intro i; dependent elimination i; [reflexivity|].
        cbn [transpose fin_match]; symmetry; apply CertificateRenaming.CertificateRenaming.rename_shift.
      - apply IHt2. }
    rewrite E; destruct (replace_form nf t1 sigma),(replace_form nf t2 (transpose sigma)); reflexivity.
  - rewrite IHt1.
    assert (E : replace_form nf t2 (transpose (fun i=>rename rho (sigma i)))=
      option_map (rename (weak rho)) (replace_form nf t2 (transpose sigma))).
    { transitivity (replace_form nf t2 (fun i=>rename (weak rho) (transpose sigma i))).
      - apply replace_form_ext; intro i; dependent elimination i; [reflexivity|].
        cbn [transpose fin_match]; symmetry; apply CertificateRenaming.CertificateRenaming.rename_shift.
      - apply IHt2. }
    rewrite E; destruct (replace_form nf t1 sigma),(replace_form nf t2 (transpose sigma)); reflexivity.
  - rewrite IHt1,IHt2.
    destruct (replace_form nf t1 sigma),(replace_form nf t2 sigma); cbn [option_map];
      [apply HN|reflexivity|reflexivity|reflexivity].
Qed.

Lemma sub_form_natural nf : AppNatural nf -> SubNatural (sub_form nf).
Proof.
  intros HN k n rho t u; unfold sub_form; rewrite replace_form_input.
  transitivity (replace_form nf t (fun i=>rename rho (@push nat 0 k u i))).
  - apply replace_form_ext; intro i; dependent elimination i; reflexivity.
  - apply replace_form_output; exact HN.
Qed.

Lemma app_form_natural nf : SubNatural nf -> AppNatural (app_form nf).
Proof.
  intros HN k n rho f u; destruct f; cbn [app_form rename option_map]; try reflexivity; apply HN.
Qed.
Lemma base_form_natural : AppNatural base_form.
Proof. intros k n rho f u; destruct f; reflexivity. Qed.

Theorem workers_natural r :
  AppNatural (fst (form_workers r)) /\ SubNatural (snd (form_workers r)).
Proof.
  induction r as [|r [HA HS]].
  - split; [exact base_form_natural|apply sub_form_natural; exact base_form_natural].
  - split; [apply app_form_natural; exact HS|].
    apply sub_form_natural,app_form_natural; exact HS.
Qed.

Corollary replace_nf_output r k (t : Term nat k) n m
  (sigma : Fin k -> Term nat n) (rho : Fin n -> Fin m) :
  replace_nf r t (fun i=>rename rho (sigma i))=option_map (rename rho) (replace_nf r t sigma).
Proof. apply replace_form_output; exact (proj1 (workers_natural r)). Qed.

Corollary apply_nf_rename r k n (rho : Fin k -> Fin n) (f u : Term nat k) :
  apply_nf r n (rename rho f) (rename rho u)=option_map (rename rho) (apply_nf r k f u).
Proof. exact (proj1 (workers_natural r) _ _ _ _ _). Qed.

Corollary subst_nf_rename r k n (rho : Fin k -> Fin n) (t : Term nat (S k)) (u : Term nat k) :
  subst_nf r 0 n (rename (weak rho) t) (rename rho u)=
    option_map (rename rho) (subst_nf r 0 k t u).
Proof. exact (proj2 (workers_natural r) _ _ _ _ _). Qed.

End NormalFormRenaming.
Print Assumptions NormalFormRenaming.replace_form_ext.
Print Assumptions NormalFormRenaming.replace_form_input.
Print Assumptions NormalFormRenaming.replace_form_output.
Print Assumptions NormalFormRenaming.workers_natural.
Print Assumptions NormalFormRenaming.replace_nf_output.
Print Assumptions NormalFormRenaming.apply_nf_rename.
Print Assumptions NormalFormRenaming.subst_nf_rename.
