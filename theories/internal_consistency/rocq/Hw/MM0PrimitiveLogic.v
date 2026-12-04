(** Small syntactic derivations used to interpret the original MM0 primitive
    schemas.  Only the frozen H Hilbert rules are used. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Hilbert Theories LogicalCertificates
  HilbertContext HilbertSubstitution PropositionalSeeds.
Import ListNotations.
Set Implicit Arguments.

Lemma mmc_context_monotone Gamma Delta p :
  h_context_derives Gamma p ->
  (forall q, In q Gamma -> In q Delta) -> h_context_derives Delta p.
Proof.
  intro H. revert Delta. induction H; intros Delta HI.
  - now apply HC_theorem.
  - apply HC_assumption; [now apply HI | assumption].
  - eapply HC_mp; [apply IHh_context_derives1 | apply IHh_context_derives2]; exact HI.
  - apply HC_generalize. apply IHh_context_derives. intros q Hq.
    apply in_map_iff in Hq as [r [E Hr]]. subst q. apply in_map. now apply HI.
Qed.
Lemma mmc_context_cons Gamma p q : h_context_derives Gamma p ->
  h_context_derives (q :: Gamma) p.
Proof. intro H. eapply mmc_context_monotone; [exact H|]. intros r Hr. now right. Qed.

Lemma mmc_context_renaming Gamma p : h_context_derives Gamma p ->
  forall rho, h_context_derives (map (ren rho) Gamma) (ren rho p).
Proof.
  intro H. induction H; intro rho; cbn [ren].
  - apply HC_theorem. now apply h_provable_renaming.
  - apply HC_assumption; [now apply in_map | now rewrite formula_wf_ren].
  - eapply HC_mp; [apply IHh_context_derives1 | apply IHh_context_derives2].
  - apply HC_generalize. specialize (IHh_context_derives (up_ren rho)).
    replace (map (ren (up_ren rho)) (map (ren S) Gamma))
      with (map (ren S) (map (ren rho) Gamma)) in IHh_context_derives.
    + exact IHh_context_derives.
    + rewrite !map_map. apply map_ext. intro q. rewrite !ren_comp.
      apply ren_ext. intro n. reflexivity.
Qed.

Lemma mmc_classical Gamma p q : formula_wf TH p = true -> formula_wf TH q = true ->
  h_context_derives Gamma (Imp (Imp (Not p) (Not q)) (Imp q p)).
Proof. intros Hp Hq. apply HC_theorem. eapply object_checker_sound. now apply check_logical_c. Qed.
Lemma mmc_contradiction Gamma p q : h_context_derives Gamma p ->
  h_context_derives Gamma (Not p) -> formula_wf TH q = true -> h_context_derives Gamma q.
Proof.
  intros Hpos Hneg Hq. eapply HC_mp; [|exact Hpos].
  eapply HC_mp; [apply mmc_classical | apply h_context_weaken; [|exact Hneg]];
    try exact Hq. exact (h_context_language Hpos).
Qed.
Lemma mmc_not_intro Gamma p : formula_wf TH p = true ->
  h_context_derives (p :: Gamma) h_false -> h_context_derives Gamma (Not p).
Proof.
  intros Hp H. eapply HC_mp; [apply HC_theorem; now apply provable_imfalse_not |].
  now apply h_context_deduction.
Qed.
Lemma mmc_reductio Gamma p : formula_wf TH p = true ->
  h_context_derives (Not p :: Gamma) h_false -> h_context_derives Gamma p.
Proof.
  intros Hp H. eapply HC_mp with (p := All (Eq (Var 0) (Var 0))).
  - eapply HC_mp; [apply mmc_classical; [exact Hp | reflexivity] |].
    now apply h_context_deduction.
  - apply HC_theorem. apply D_Gen. eapply object_checker_sound.
    apply check_logical_refl. reflexivity.
Qed.

Lemma mmc_and_left Gamma p q : h_context_derives Gamma (And p q) ->
  h_context_derives Gamma p.
Proof.
  intro H. pose proof (h_context_language H) as HW.
  cbn [And formula_wf] in HW. apply andb_true_iff in HW as [Hp Hq].
  apply mmc_reductio; [exact Hp |].
  eapply mmc_contradiction with (p := Imp p (Not q)); [|now apply mmc_context_cons |reflexivity].
  apply h_context_deduction; [exact Hp |].
  eapply mmc_contradiction with (p := p); [| |exact Hq];
    apply HC_assumption; [cbn; auto |exact Hp |cbn; auto |exact Hp].
Qed.
Lemma mmc_and_right Gamma p q : h_context_derives Gamma (And p q) ->
  h_context_derives Gamma q.
Proof.
  intro H. pose proof (h_context_language H) as HW.
  cbn [And formula_wf] in HW. apply andb_true_iff in HW as [Hp Hq].
  apply mmc_reductio; [exact Hq |].
  eapply mmc_contradiction with (p := Imp p (Not q)); [|now apply mmc_context_cons |reflexivity].
  apply h_context_weaken; [exact Hp |]. apply HC_assumption; [now left |exact Hq].
Qed.
Lemma mmc_iff_left Gamma p q : h_context_derives Gamma (Iff p q) ->
  h_context_derives Gamma (Imp p q).
Proof. apply mmc_and_left. Qed.
Lemma mmc_iff_right Gamma p q : h_context_derives Gamma (Iff p q) ->
  h_context_derives Gamma (Imp q p).
Proof. apply mmc_and_right. Qed.

Definition mmc_equivalent Gamma p q :=
  h_context_derives Gamma (Imp p q) /\ h_context_derives Gamma (Imp q p).
Lemma mmc_equivalent_not Gamma p q : mmc_equivalent Gamma p q ->
  mmc_equivalent Gamma (Not p) (Not q).
Proof.
  intros [Hpq Hqp]. pose proof (h_context_language Hpq) as HW.
  cbn in HW. apply andb_true_iff in HW as [Hp Hq].
  assert (R : forall p q, formula_wf TH p = true -> formula_wf TH q = true ->
    h_context_derives Gamma (Imp q p) -> h_context_derives Gamma (Imp (Not p) (Not q))).
  { intros a b Ha Hb Hba. apply h_context_deduction; [exact Ha |].
    apply mmc_not_intro; [exact Hb |].
    eapply mmc_contradiction with (p := a); [| |reflexivity].
    - eapply HC_mp; [do 2 apply mmc_context_cons; exact Hba |].
      apply HC_assumption; [now left |exact Hb].
    - apply HC_assumption; [cbn; auto |exact Ha]. }
  split; now apply R.
Qed.
Lemma mmc_equivalent_imp Gamma p p' q q' :
  mmc_equivalent Gamma p p' -> mmc_equivalent Gamma q q' ->
  mmc_equivalent Gamma (Imp p q) (Imp p' q').
Proof.
  intros [Hpp' Hp'p] [Hqq' Hq'q].
  assert (R : forall p p' q q', h_context_derives Gamma (Imp p' p) ->
    h_context_derives Gamma (Imp q q') ->
    h_context_derives Gamma (Imp (Imp p q) (Imp p' q'))).
  { intros a a' b b' Ha Hb.
    pose proof (h_context_language Ha) as HWa. pose proof (h_context_language Hb) as HWb.
    cbn in HWa, HWb. apply andb_true_iff in HWa as [Ha' Ha0].
    apply andb_true_iff in HWb as [Hb0 Hb'].
    apply h_context_deduction; [cbn; now rewrite Ha0, Hb0 |].
    apply h_context_deduction; [exact Ha' |].
    eapply HC_mp; [do 2 apply mmc_context_cons; exact Hb |].
    eapply HC_mp; [apply HC_assumption; [cbn; auto |cbn; now rewrite Ha0, Hb0] |].
    eapply HC_mp; [do 2 apply mmc_context_cons; exact Ha |].
    apply HC_assumption; [now left |exact Ha']. }
  split; now apply R.
Qed.
Lemma mmc_equivalent_all Gamma p q : mmc_equivalent (map (ren S) Gamma) p q ->
  mmc_equivalent Gamma (All p) (All q).
Proof. intros [H H']. split; now apply h_context_all_map. Qed.

Print Assumptions mmc_context_renaming.
Print Assumptions mmc_equivalent_not.
Print Assumptions mmc_equivalent_imp.
Print Assumptions mmc_equivalent_all.
