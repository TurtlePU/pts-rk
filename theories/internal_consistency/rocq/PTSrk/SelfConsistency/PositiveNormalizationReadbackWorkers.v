(** Successful original workers factor through operations on full normal
    forms. This is forward coherence, not a source-admission theorem. The
    original checks still account for discarded annotations and arguments. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationStratified PositiveNormalizationPartialSoundness
  PositiveNormalizationReadback.

Module PositiveNormalizationReadbackWorkers.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationPartialSoundness.PositiveNormalizationPartialSoundness
  PositiveNormalizationReadback.PositiveNormalizationReadback.

Definition FormApp := forall n, Term nat n -> Term nat n -> option (Term nat n).
Definition FormSub := forall m n, Term nat (S m+n) -> Term nat n ->
  option (Term nat (m+n)).

Fixpoint replace_form (ap : FormApp) {k} (t : Term nat k) {n}
  (sigma : Fin k -> Term nat n) : option (Term nat n) :=
  match t with
  | 𝓤 i => Some (𝓤 i)
  | var i => Some (sigma i)
  | Π A B => match replace_form ap A sigma,replace_form ap B (transpose sigma) with
      | Some A',Some B' => Some (Π A' B') | _,_ => None end
  | lam A b => match replace_form ap A sigma,replace_form ap b (transpose sigma) with
      | Some A',Some b' => Some (lam A' b') | _,_ => None end
  | app f u => match replace_form ap f sigma,replace_form ap u sigma with
      | Some f',Some u' => ap n f' u' | _,_ => None end
  end.

Definition sub_form (ap : FormApp) : FormSub :=
  fun m n t u => replace_form ap t (@push nat m n u).
Definition app_form (sb : FormSub) : FormApp := fun n f u =>
  match f with lam _ b => sb 0 n b u | _ => Some (app f u) end.
Definition base_form : FormApp := fun n f u =>
  match f with lam _ _ => None | _ => Some (app f u) end.

Fixpoint form_workers r : (FormApp * FormSub)%type :=
  match r with
  | 0 => (base_form,sub_form base_form)
  | S k => let ap := app_form (snd (form_workers k)) in (ap,sub_form ap)
  end.

Definition NeutralForms (ap : FormApp) := forall n (f u : Term nat n),
  isLambda f=false -> ap n f u=Some (app f u).
Definition ApplicationReads (ap : AppWorker) (nf : FormApp) :=
  forall n df (f u : Term nat n) du d F U,
  checkN f df=true -> checkN u du=true ->
  readN f df=Some F -> readN u du=Some U -> ap n df f u du=Some d ->
  exists V, readN (app f u) d=Some V /\ nf n F U=Some V.
Definition NormalReads (sb : SubWorker) (nf : FormSub) d :=
  forall m n (t : Term nat (S m+n)) (u : Term nat n) du d' T U,
  checkN t d=true -> checkN u du=true ->
  readN t d=Some T -> readN u du=Some U -> sb m n d t u du=Some d' ->
  exists V, readN (t ◁ᵢ u) d'=Some V /\ nf m n T U=Some V.
Definition SubstitutionReads (sb : SubWorker) (nf : FormSub) :=
  forall d, NormalReads sb nf d.
Definition AtomicReads (ap : AppWorker) (nf : FormApp) a :=
  forall m n (t : Term nat (S m+n)) (u : Term nat n) du a' T U,
  checkA t a=true -> checkN u du=true ->
  readA t a=Some T -> readN u du=Some U -> subA_with ap a t u du=Some a' ->
  exists V, readN (t ◁ᵢ u) (forget_atomic a')=Some V /\ sub_form nf m n T U=Some V.

Theorem substitution_with_reads ap nf :
  ApplicationSafe ap -> NeutralForms nf -> ApplicationReads ap nf ->
  (forall d, NormalReads (sub_worker ap) (sub_form nf) d) /\
  (forall a, AtomicReads ap nf a) /\ (forall w : WCert, True).
Proof.
  intros HS HNeutral HApp; apply certificates_induction;
    unfold NormalReads,AtomicReads,sub_worker.
  - intros a IH m n t u du d' T U HC HU HT EU HO.
    cbn [subN_with] in HO.
    destruct (subA_with ap a t u du) as [a'|] eqn:EA; try discriminate.
    inversion HO; subst d'; eapply IH; eauto.
  - intros da IHA db IHB m n t u du d' T U HC HU HT EU HO.
    destruct t; try discriminate; apply andb_true_iff in HC as [HA HB].
    cbn [readN] in HT.
    destruct (readN t1 da) as [A|] eqn:EA; try discriminate.
    destruct (readN t2 db) as [B|] eqn:EB; try discriminate.
    inversion HT; subst T; cbn [subN_with] in HO.
    destruct (subN_with ap da t1 u du) as [a'|] eqn:OA; try discriminate.
    destruct (@subN_with ap db (S m) n t2 u du) as [b'|] eqn:OB; try discriminate.
    inversion HO; subst d'.
    destruct (IHA _ _ _ _ _ _ _ _ HA HU EA EU OA) as [A' [RA CA]].
    destruct (IHB (S m) n t2 u du b' B U HB HU EB EU OB) as [B' [RB CB]].
    exists (lam A' B'); split.
    + change (match readN (t1 ◁ᵢ u) a',readN (t2 ◁ᵢ u) b' with
        | Some x,Some y => Some (lam x y) | _,_ => None end=Some (lam A' B')).
      now rewrite RA,RB.
    + change (match sub_form nf m n A U,sub_form nf (S m) n B U with
        | Some x,Some y => Some (lam x y) | _,_ => None end=Some (lam A' B')).
      now rewrite CA,CB.
  - intros w _ q IH m n t u du d' T U HC HU HT EU HO.
    cbn [checkN] in HC; cbn [readN] in HT; cbn [subN_with] in HO.
    destruct (witness_target t w) as [v|] eqn:EV; try discriminate.
    apply andb_true_iff in HC as [HW HQ].
    destruct (subW_with ap w t u du) as [w'|] eqn:OW; try discriminate.
    destruct (subN_with ap q v u du) as [q'|] eqn:OQ; try discriminate.
    inversion HO; subst d'.
    destruct (IH _ _ _ _ _ _ _ _ HQ HU HT EU OQ) as [V [RV CV]].
    exists V; split; [|exact CV].
    cbn [readN]; rewrite (witness_target_sub_with ap w m n t u du w' OW),EV.
    exact RV.
  - intros m n t u du d' T U HC HU HT EU HO.
    destruct t; try discriminate; inversion HT; inversion HO; subst; exists (𝓤 n0); split; reflexivity.
  - intros m n t u du d' T U HC HU HT EU HO.
    destruct t; try discriminate; inversion HT; subst T; cbn [subA_with] in HO.
    destruct (cut_variable m n f) as [i|] eqn:EI; inversion HO; subst d'.
    + exists (var i); split.
      * rewrite (cut_variable_unselected m n f i u EI); reflexivity.
      * change (Some ((var f) ◁ᵢ U)=Some (var i)).
        now rewrite (cut_variable_unselected m n f i U EI).
    + apply cut_variable_selected in EI; subst f.
      exists (rename up U); split.
      * rewrite selected_substitution; cbn [forget_atomic].
        rewrite (proj1 readback_rename),EU; reflexivity.
      * change (Some (@subst_at nat m n (var division) U)=Some (rename up U)).
        now rewrite selected_substitution.
  - intros da IHA db IHB m n t u du d' T U HC HU HT EU HO.
    destruct t; try discriminate; apply andb_true_iff in HC as [HA HB].
    cbn [readA] in HT.
    destruct (readN t1 da) as [A|] eqn:EA; try discriminate.
    destruct (readN t2 db) as [B|] eqn:EB; try discriminate.
    inversion HT; subst T; cbn [subA_with] in HO.
    destruct (subN_with ap da t1 u du) as [a'|] eqn:OA; try discriminate.
    destruct (@subN_with ap db (S m) n t2 u du) as [b'|] eqn:OB; try discriminate.
    inversion HO; subst d'.
    destruct (IHA _ _ _ _ _ _ _ _ HA HU EA EU OA) as [A' [RA CA]].
    destruct (IHB (S m) n t2 u du b' B U HB HU EB EU OB) as [B' [RB CB]].
    exists (Π A' B'); split.
    + change (match readN (t1 ◁ᵢ u) a',readN (t2 ◁ᵢ u) b' with
        | Some x,Some y => Some (Π x y) | _,_ => None end=Some (Π A' B')).
      now rewrite RA,RB.
    + change (match sub_form nf m n A U,sub_form nf (S m) n B U with
        | Some x,Some y => Some (Π x y) | _,_ => None end=Some (Π A' B')).
      now rewrite CA,CB.
  - intros df IHF dx IHX m n t u du d' T U HC HU HT EU HO.
    destruct t; try discriminate; apply andb_true_iff in HC as [HF HX].
    cbn [readA] in HT.
    destruct (readA t1 df) as [F|] eqn:EF; try discriminate.
    destruct (readN t2 dx) as [X|] eqn:EX; try discriminate.
    inversion HT; subst T; cbn [subA_with] in HO.
    destruct (subA_with ap df t1 u du) as [[a'|q]|] eqn:OF; try discriminate;
      destruct (subN_with ap dx t2 u du) as [x'|] eqn:OX; try discriminate.
    + inversion HO; subst d'.
      destruct (IHF _ _ _ _ _ _ _ _ HF HU EF EU OF) as [F' [RF CF]].
      destruct (IHX _ _ _ _ _ _ _ _ HX HU EX EU OX) as [X' [RX CX]].
      pose proof (proj1 (proj2 (substitution_with_safe ap HS)) df
        m n t1 u du (inl a') HF HU OF) as HC'.
      destruct (proj1 (proj2 readback_accepted) a' _ _ HC')
        as [v [RV [NV [LV Hrest]]]].
      change (readA (t1 ◁ᵢ u) a'=Some F') in RF.
      assert (v=F') by congruence; subst v.
      exists (app F' X'); split.
      * change (match readA (t1 ◁ᵢ u) a',readN (t2 ◁ᵢ u) x' with
          | Some f,Some x => Some (app f x) | _,_ => None end=Some (app F' X')).
        now rewrite RF,RX.
      * change (match sub_form nf m n F U,sub_form nf m n X U with
          | Some f,Some x => nf (m+n) f x | _,_ => None end=Some (app F' X')).
        rewrite CF,CX; apply HNeutral; exact LV.
    + destruct (ap (m+n) q (t1 ◁ᵢ u) (t2 ◁ᵢ u) x') as [q'|] eqn:OQ;
        try discriminate; inversion HO; subst d'.
      destruct (IHF _ _ _ _ _ _ _ _ HF HU EF EU OF) as [F' [RF CF]].
      destruct (IHX _ _ _ _ _ _ _ _ HX HU EX EU OX) as [X' [RX CX]].
      pose proof (proj1 (proj2 (substitution_with_safe ap HS)) df
        m n t1 u du (inr q) HF HU OF) as HQ.
      pose proof (proj1 (substitution_with_safe ap HS) dx
        m n t2 u du x' HX HU OX) as HXC.
      destruct (HApp _ _ _ _ _ _ _ _ HQ HXC RF RX OQ) as [V [RV CV]].
      exists V; split; [exact RV|].
      change (match sub_form nf m n F U,sub_form nf m n X U with
        | Some f,Some x => nf (m+n) f x | _,_ => None end=Some V).
      now rewrite CF,CX.
  - intros; exact I.
  - intros; exact I.
Qed.

Theorem application_with_reads sb nf :
  SubstitutionReads sb nf -> ApplicationReads (app_worker sb) (app_form nf).
Proof.
  intros HS n df; revert n; induction df as [a|da IHA db IHB|w q IH];
    intros n f u du d F U HC HU HF EU HO.
  - inversion HO; subst d.
    destruct (proj1 (proj2 readback_accepted) a _ _ HC)
      as [v [RV [NV [LV Hrest]]]].
    change (readA f a=Some F) in HF; assert (v=F) by congruence; subst v.
    exists (app F U); split.
    + cbn [readN readA]; now rewrite HF,EU.
    + unfold app_form; destruct F; try reflexivity; discriminate LV.
  - destruct f; try discriminate; apply andb_true_iff in HC as [HA HB].
    cbn [readN] in HF.
    destruct (readN f1 da) as [A|] eqn:EA; try discriminate.
    destruct (readN f2 db) as [B|] eqn:EB; try discriminate.
    inversion HF; subst F; cbn [app_worker app_with] in HO.
    destruct (sb 0 n db f2 u du) as [q|] eqn:OQ; try discriminate.
    inversion HO; subst d.
    destruct (HS db 0 n f2 u du q B U HB HU EB EU OQ) as [V [RV CV]].
    exists V; split; [exact RV|exact CV].
  - cbn [checkN] in HC; cbn [readN] in HF; cbn [app_worker app_with] in HO.
    destruct (witness_target f w) as [g|] eqn:EG; try discriminate.
    apply andb_true_iff in HC as [HW HQ].
    destruct (app_with sb q g u du) as [q'|] eqn:OQ; try discriminate.
    inversion HO; subst d.
    destruct (IH _ _ _ _ _ _ _ HQ HU HF EU OQ) as [V [RV CV]].
    exists V; split; [|exact CV].
    cbn [readN witness_target]; rewrite EG; exact RV.
Qed.

Lemma base_neutral : NeutralForms base_form.
Proof. intros n f u H; destruct f; try reflexivity; discriminate. Qed.
Lemma app_neutral sb : NeutralForms (app_form sb).
Proof. intros n f u H; destruct f; try reflexivity; discriminate. Qed.
Lemma reject_reads : ApplicationReads reject_app base_form.
Proof. intros n df f u du d F U HC HU HF EU HO; discriminate HO. Qed.

Theorem workers_readback r :
  ApplicationReads (fst (workers r)) (fst (form_workers r)) /\
  SubstitutionReads (snd (workers r)) (snd (form_workers r)).
Proof.
  induction r as [|r [HA HS]].
  - split; [exact reject_reads|].
    exact (proj1 (substitution_with_reads reject_app base_form
      reject_app_safe base_neutral reject_reads)).
  - pose proof (application_with_reads _ _ HS) as H.
    split; [exact H|].
    exact (proj1 (substitution_with_reads _ _
      (application_with_safe _ (proj2 (workers_safe r))) (app_neutral _) H)).
Qed.

Corollary apply_at_reads r : ApplicationReads (apply_at r) (fst (form_workers r)).
Proof. exact (proj1 (workers_readback r)). Qed.
Corollary substitute_at_reads r :
  SubstitutionReads (substitute_at r) (snd (form_workers r)).
Proof. exact (proj2 (workers_readback r)). Qed.

Corollary application_readback_coherent r n (f u g v : Term nat n) df du dg dv p q F U :
  checkN f df=true -> checkN u du=true -> checkN g dg=true -> checkN v dv=true ->
  readN f df=Some F -> readN g dg=Some F -> readN u du=Some U -> readN v dv=Some U ->
  apply_at r n df f u du=Some p -> apply_at r n dg g v dv=Some q ->
  readN (app f u) p=readN (app g v) q.
Proof.
  intros HF HU HG HV RF RG RU RV OP OQ.
  destruct (apply_at_reads r _ _ _ _ _ _ _ _ HF HU RF RU OP) as [P [RP CP]].
  destruct (apply_at_reads r _ _ _ _ _ _ _ _ HG HV RG RV OQ) as [Q [RQ CQ]].
  congruence.
Qed.

Corollary substitution_readback_coherent r m n (t s : Term nat (S m+n))
  (u v : Term nat n) dt ds du dv p q T U :
  checkN t dt=true -> checkN s ds=true -> checkN u du=true -> checkN v dv=true ->
  readN t dt=Some T -> readN s ds=Some T -> readN u du=Some U -> readN v dv=Some U ->
  substitute_at r m n dt t u du=Some p -> substitute_at r m n ds s v dv=Some q ->
  readN (t ◁ᵢ u) p=readN (s ◁ᵢ v) q.
Proof.
  intros HT HS HU HV RT RS RU RV OP OQ.
  destruct (substitute_at_reads r dt m n t u du p T U HT HU RT RU OP) as [P [RP CP]].
  destruct (substitute_at_reads r ds m n s v dv q T U HS HV RS RV OQ) as [Q [RQ CQ]].
  congruence.
Qed.

End PositiveNormalizationReadbackWorkers.
Print Assumptions PositiveNormalizationReadbackWorkers.substitution_with_reads.
Print Assumptions PositiveNormalizationReadbackWorkers.application_with_reads.
Print Assumptions PositiveNormalizationReadbackWorkers.workers_readback.
Print Assumptions PositiveNormalizationReadbackWorkers.apply_at_reads.
Print Assumptions PositiveNormalizationReadbackWorkers.substitute_at_reads.
Print Assumptions PositiveNormalizationReadbackWorkers.application_readback_coherent.
Print Assumptions PositiveNormalizationReadbackWorkers.substitution_readback_coherent.
