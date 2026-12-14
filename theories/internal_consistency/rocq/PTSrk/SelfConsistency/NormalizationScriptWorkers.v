(** Exact readback realization of normal-form operations. Unlike the original
    strong workers, these auxiliary scripts omit checks for discarded fields.
    Their output is used only for equality of readbacks, never as evidence
    that the original normalization checker accepts. *)
From Stdlib Require Import Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationStratified PositiveNormalizationReadback
  PositiveNormalizationReadbackWorkers NormalizationReadbackScripts.

Module NormalizationScriptWorkers.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationReadbackWorkers.PositiveNormalizationReadbackWorkers
  NormalizationReadbackScripts.NormalizationReadbackScripts.

Definition lift_scripts {k} (ds : Fin k -> NCert) : Fin (S k) -> NCert :=
  fin_match (NAtomic AVar) ds.
Definition ReplaceWorker := forall k n, NCert -> Term nat k ->
  (Fin k -> Term nat n) -> (Fin k -> NCert) -> option NCert.

Fixpoint replaceN_script (ap : AppWorker) (d : NCert) {k n} (t : Term nat k)
  (sigma : Fin k -> Term nat n) (ds : Fin k -> NCert) {struct d} : option NCert :=
  match d with
  | NAtomic a => replaceA_script ap a t sigma ds
  | NLambda da db => match t with
      | lam A b => match replaceN_script ap da A sigma ds,
          replaceN_script ap db b (transpose sigma) (lift_scripts ds) with
          | Some a,Some b => Some (NLambda a b) | _,_ => None end
      | _ => None end
  | NExpand w q => match witness_target t w with
      | Some v => option_map (NExpand w) (replaceN_script ap q v sigma ds)
      | None => None end
  end
with replaceA_script (ap : AppWorker) (a : ACert) {k n} (t : Term nat k)
  (sigma : Fin k -> Term nat n) (ds : Fin k -> NCert) {struct a} : option NCert :=
  match a with
  | ASort => match t with 𝓤 _ => Some (NAtomic ASort) | _ => None end
  | AVar => match t with var i => Some (ds i) | _ => None end
  | AProduct da db => match t with
      | Π A B => match replaceN_script ap da A sigma ds,
          replaceN_script ap db B (transpose sigma) (lift_scripts ds) with
          | Some a,Some b => Some (NAtomic (AProduct a b)) | _,_ => None end
      | _ => None end
  | AApplication df du => match t with
      | app f u => match replaceA_script ap df f sigma ds,replaceN_script ap du u sigma ds with
          | Some f',Some u' => ap n f' (replace sigma f) (replace sigma u) u'
          | _,_ => None end
      | _ => None end
  end.

Definition replace_worker (ap : AppWorker) : ReplaceWorker :=
  fun k n d t sigma ds => replaceN_script ap d t sigma ds.
Definition single_scripts m n du (i : Fin (S m+n)) :=
  match cut_variable m n i with Some _=>NAtomic AVar | None=>du end.
Definition specialize_replace (rp : ReplaceWorker) : SubWorker :=
  fun m n d t u du => rp (S m+n) (m+n) d t (push u) (single_scripts m n du).
Definition reject_sub : SubWorker := fun _ _ _ _ _ _ => None.

Fixpoint script_workers r : (AppWorker * ReplaceWorker)%type :=
  match r with
  | 0 => let ap := app_worker reject_sub in (ap,replace_worker ap)
  | S k => let ap := app_worker (specialize_replace (snd (script_workers k))) in
      (ap,replace_worker ap)
  end.

Definition Related {n} (t : Term nat n) (p : option NCert) (v : option (Term nat n)) :=
  match p,v with
  | None,None => True
  | Some d,Some u => readN t d=Some u
  | _,_ => False end.
Definition EnvironmentReads {k n} (sigma tau : Fin k -> Term nat n) ds :=
  forall i, readN (sigma i) (ds i)=Some (tau i).
Definition AppRelated (ap : AppWorker) (nf : FormApp) :=
  forall n d (f u : Term nat n) du F U,
  readN f d=Some F -> readN u du=Some U ->
  Related (app f u) (ap n d f u du) (nf n F U).
Definition ReplaceRelated (rp : ReplaceWorker) (nf : FormApp) :=
  forall k n d (t T : Term nat k) (sigma tau : Fin k -> Term nat n) ds,
  readN t d=Some T -> EnvironmentReads sigma tau ds ->
  Related (replace sigma t) (rp k n d t sigma ds) (replace_form nf T tau).
Definition SubRelated (sb : SubWorker) (nf : FormSub) :=
  forall m n d (t : Term nat (S m+n)) (u : Term nat n) du T U,
  readN t d=Some T -> readN u du=Some U ->
  Related (t ◁ᵢ u) (sb m n d t u du) (nf m n T U).

Lemma lifted_reads k n (sigma tau : Fin k -> Term nat n) ds :
  EnvironmentReads sigma tau ds ->
  EnvironmentReads (transpose sigma) (transpose tau) (lift_scripts ds).
Proof.
  intros H i; dependent elimination i as [fzero|fsucc i]; [reflexivity|].
  change (readN (shift (sigma i)) (ds i)=Some (shift (tau i))).
  unfold shift; rewrite (proj1 readback_rename),H; reflexivity.
Qed.

Theorem replacement_with_related ap nf : AppRelated ap nf ->
  (forall d k n (t T : Term nat k) (sigma tau : Fin k -> Term nat n) ds,
    readN t d=Some T -> EnvironmentReads sigma tau ds ->
    Related (replace sigma t) (replaceN_script ap d t sigma ds) (replace_form nf T tau)) /\
  (forall a k n (t T : Term nat k) (sigma tau : Fin k -> Term nat n) ds,
    readA t a=Some T -> EnvironmentReads sigma tau ds ->
    Related (replace sigma t) (replaceA_script ap a t sigma ds) (replace_form nf T tau)) /\
  (forall w : WCert, True).
Proof.
  intro HApp; apply certificates_induction.
  - intros a IH; exact IH.
  - intros da IHA db IHB k n t T sigma tau ds ET HE; destruct t; try discriminate.
    cbn [readN] in ET.
    destruct (readN t1 da) as [A|] eqn:EA; try discriminate.
    destruct (readN t2 db) as [B|] eqn:EB; try discriminate; inversion ET; subst T.
    pose proof (IHA _ _ _ _ _ _ _ EA HE) as HA.
    pose proof (IHB _ _ _ _ _ _ _ EB (lifted_reads _ _ _ _ _ HE)) as HB.
    cbn [replaceN_script replace_form replace].
    destruct (replaceN_script ap da t1 sigma ds),
      (replace_form nf A tau),
      (replaceN_script ap db t2 (transpose sigma) (lift_scripts ds)),
      (replace_form nf B (transpose tau)); cbn [Related] in HA,HB|-*;
      try contradiction; try exact I.
    cbn [readN]; now rewrite HA,HB.
  - intros w _ q IH k n t T sigma tau ds ET HE; cbn [readN] in ET.
    destruct (witness_target t w) as [v|] eqn:EV; try discriminate.
    pose proof (IH _ _ _ _ _ _ _ ET HE) as HQ.
    cbn [replaceN_script]; rewrite EV.
    destruct (replaceN_script ap q v sigma ds),(replace_form nf T tau);
      cbn [Related option_map] in HQ|-*; try contradiction; try exact I.
    cbn [readN]; rewrite (witness_target_replace _ _ _ _ _ _ EV); exact HQ.
  - intros k n t T sigma tau ds ET HE; destruct t; try discriminate;
      inversion ET; subst; reflexivity.
  - intros k n t T sigma tau ds ET HE; destruct t; try discriminate;
      inversion ET; subst; apply HE.
  - intros da IHA db IHB k n t T sigma tau ds ET HE; destruct t; try discriminate.
    cbn [readA] in ET.
    destruct (readN t1 da) as [A|] eqn:EA; try discriminate.
    destruct (readN t2 db) as [B|] eqn:EB; try discriminate; inversion ET; subst T.
    pose proof (IHA _ _ _ _ _ _ _ EA HE) as HA.
    pose proof (IHB _ _ _ _ _ _ _ EB (lifted_reads _ _ _ _ _ HE)) as HB.
    cbn [replaceA_script replace_form replace].
    destruct (replaceN_script ap da t1 sigma ds),
      (replace_form nf A tau),
      (replaceN_script ap db t2 (transpose sigma) (lift_scripts ds)),
      (replace_form nf B (transpose tau)); cbn [Related] in HA,HB|-*;
      try contradiction; try exact I.
    cbn [readN readA]; now rewrite HA,HB.
  - intros df IHF du IHU k n t T sigma tau ds ET HE; destruct t; try discriminate.
    cbn [readA] in ET.
    destruct (readA t1 df) as [F|] eqn:EF; try discriminate.
    destruct (readN t2 du) as [U|] eqn:EU; try discriminate; inversion ET; subst T.
    pose proof (IHF _ _ _ _ _ _ _ EF HE) as HF.
    pose proof (IHU _ _ _ _ _ _ _ EU HE) as HU.
    cbn [replaceA_script replace_form replace].
    destruct (replaceA_script ap df t1 sigma ds), (replace_form nf F tau),
      (replaceN_script ap du t2 sigma ds),(replace_form nf U tau);
      cbn [Related] in HF,HU|-*; try contradiction; try exact I.
    eapply HApp; eauto.
  - intros; exact I.
  - intros; exact I.
Qed.

Lemma single_reads m n (u U : Term nat n) du : readN u du=Some U ->
  EnvironmentReads (@push nat m n u) (push U) (single_scripts m n du).
Proof.
  intros HU i; unfold single_scripts.
  destruct (cut_variable m n i) as [j|] eqn:EI.
  - change (readN (@subst_at nat m n (var i) u) (NAtomic AVar)=
      Some (@subst_at nat m n (var i) U)).
    rewrite (cut_variable_unselected m n i j u EI),
      (cut_variable_unselected m n i j U EI); reflexivity.
  - apply cut_variable_selected in EI; subst i.
    change (readN (@subst_at nat m n (var division) u) du=
      Some (@subst_at nat m n (var division) U)).
    rewrite !selected_substitution,(proj1 readback_rename),HU; reflexivity.
Qed.

Lemma specialize_related rp nf : ReplaceRelated rp nf ->
  SubRelated (specialize_replace rp) (sub_form nf).
Proof.
  intros H m n d t u du T U HT HU; apply H; [exact HT|apply single_reads; exact HU].
Qed.

Theorem application_with_related sb nf : SubRelated sb nf ->
  AppRelated (app_worker sb) (app_form nf).
Proof.
  intros HS n d; revert n; induction d as [a|da IHA db IHB|w q IH];
    intros n f u du F U EF EU.
  - destruct (proj1 (proj2 readback_formed) a _ _ _ EF) as [_ [LF _]].
    change (Related (app f u) (Some (NAtomic (AApplication a du))) (app_form nf n F U)).
    rewrite (app_neutral nf _ _ _ LF); cbn [Related readN readA].
    change (readA f a=Some F) in EF; now rewrite EF,EU.
  - destruct f; try discriminate; cbn [readN] in EF.
    destruct (readN f1 da) as [A|] eqn:EA; try discriminate.
    destruct (readN f2 db) as [B|] eqn:EB; try discriminate; inversion EF; subst F.
    pose proof (HS 0 n db f2 u du B U EB EU) as HB.
    cbn [app_worker app_with app_form].
    destruct (sb 0 n db f2 u du),(nf 0 n B U);
      cbn [Related option_map] in HB|-*; try contradiction; try exact I.
    exact HB.
  - cbn [readN] in EF; destruct (witness_target f w) as [g|] eqn:EG; try discriminate.
    pose proof (IH _ _ _ _ _ _ EF EU) as HQ.
    cbn [app_worker app_with]; rewrite EG.
    change (Related (app g u) (app_with sb q g u du) (app_form nf n F U)) in HQ.
    destruct (app_with sb q g u du),(app_form nf n F U);
      cbn [Related option_map] in HQ|-*; try contradiction; try exact I.
    cbn [readN witness_target]; rewrite EG; exact HQ.
Qed.

Lemma form_substitution r : snd (form_workers r)=sub_form (fst (form_workers r)).
Proof. destruct r; reflexivity. Qed.

Theorem workers_related r :
  AppRelated (fst (script_workers r)) (fst (form_workers r)) /\
  ReplaceRelated (snd (script_workers r)) (fst (form_workers r)).
Proof.
  induction r as [|r [HA HR]].
  - assert (HA : AppRelated (app_worker reject_sub) base_form).
    { apply (application_with_related reject_sub (fun _ _ _ _=>None)).
      intros m n d t u du T U HT HU; exact I. }
    split; [exact HA|].
    intros k n d; apply (proj1 (replacement_with_related _ _ HA) d k n).
  - pose proof (application_with_related _ _ (specialize_related _ _ HR)) as H.
    rewrite <- form_substitution in H.
    split; [exact H|].
    intros k n d; apply (proj1 (replacement_with_related _ _ H) d k n).
Qed.

Definition script_value p := match p with Some d=>d | None=>NAtomic ASort end.

Lemma related_value n (t V : Term nat n) p :
  Related t p (Some V) -> readN t (script_value p)=Some V.
Proof. destruct p; cbn [Related script_value]; [auto|contradiction]. Qed.

Theorem replacement_value r k n d (t T : Term nat k)
  (sigma tau : Fin k -> Term nat n) ds V :
  readN t d=Some T -> EnvironmentReads sigma tau ds ->
  replace_form (fst (form_workers r)) T tau=Some V ->
  readN (replace sigma t)
    (script_value (snd (script_workers r) k n d t sigma ds))=Some V.
Proof.
  intros HT HE HV; apply related_value.
  pose proof (proj2 (workers_related r) _ _ _ _ _ _ _ _ HT HE) as H; now rewrite HV in H.
Qed.

Theorem application_value r n d (f u F U V : Term nat n) du :
  readN f d=Some F -> readN u du=Some U -> fst (form_workers r) n F U=Some V ->
  readN (app f u) (script_value (fst (script_workers r) n d f u du))=Some V.
Proof.
  intros HF HU HV; apply related_value.
  pose proof (proj1 (workers_related r) _ _ _ _ _ _ _ HF HU) as H; now rewrite HV in H.
Qed.

End NormalizationScriptWorkers.
Print Assumptions NormalizationScriptWorkers.replacement_with_related.
Print Assumptions NormalizationScriptWorkers.specialize_related.
Print Assumptions NormalizationScriptWorkers.application_with_related.
Print Assumptions NormalizationScriptWorkers.workers_related.
Print Assumptions NormalizationScriptWorkers.replacement_value.
Print Assumptions NormalizationScriptWorkers.application_value.
