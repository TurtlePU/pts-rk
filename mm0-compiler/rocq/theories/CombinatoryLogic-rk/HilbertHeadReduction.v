From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Reduction Congruence AbstractRewriting.
From PTSrk.Combinatory Require Import ProductExposure.

(** Exact head-beta postponement for the ORIGINAL annotated reduction.

    Before a distinguished head redex contracts, every step preserves that
    redex and reduces its contractum. Annotation steps are erased by its
    contraction; body and argument steps commute with original substitution.
    Thus a reduction to a non-application target can contract this head first
    and still reach the SAME target, without typing, normalization, eta, or
    a common-reduct replacement of that target. *)
Module HilbertHeadReduction.
Import ProductExposure.

Inductive HeadBeta {n} : Term nat n -> Term nat n -> Prop :=
| head_beta A M x : HeadBeta (app (lam A M) x) (subst M x)
| head_app f g x : HeadBeta f g -> HeadBeta (app f x) (app g x).

Lemma head_beta_application {n} (t u : Term nat n) :
  HeadBeta t u -> exists f x, t = app f x.
Proof. intro H; destruct H; eauto. Qed.

Lemma head_beta_apps {n} (xs : list (Term nat n)) M N :
  HeadBeta M N -> HeadBeta (apps M xs) (apps N xs).
Proof.
  revert M N. induction xs; intros M N H; cbn; [exact H |].
  apply IHxs, head_app, H.
Qed.

(** Either the distinguished redex has contracted, or its residual remains
    at the head and its contractum is reachable from the original one. *)
Theorem head_beta_step {n} (t u : Term nat n) :
  HeadBeta t u -> forall v, t →ᵝ v ->
  u ↠ᵝ v \/ exists u', HeadBeta v u' /\ u ↠ᵝ u'.
Proof.
  intro HB. induction HB as [A M x | f g x Hfg IH]; intros v H.
  - dependent elimination H.
    + match goal with Hlam : lam _ _ →ᵝ _ |- _ =>
        dependent elimination Hlam end.
      * right. eexists. split; [constructor | reflexivity].
      * right. eexists. split; [constructor |].
        unfold subst. apply rtc_in, replace_step. assumption.
    + right. eexists. split; [constructor |].
      apply rtc_sub, rtc_in. assumption.
    + left. reflexivity.
  - dependent elimination H.
    + match goal with Hstep : _ →ᵝ _ |- _ =>
        destruct (IH _ Hstep) as [Hdone | [u' [Hremain Hpath]]] end.
      * left. apply app_cong_l. exact Hdone.
      * right. eexists. split.
        -- apply head_app. exact Hremain.
        -- apply app_cong_l. exact Hpath.
    + right. eexists. split; [apply head_app; exact Hfg |].
      apply app_cong_r, rtc_in. assumption.
    + inversion Hfg.
Qed.

Theorem head_beta_postponement {n} (t v : Term nat n) :
  t ↠ᵝ v -> (forall f x, v <> app f x) ->
  forall u, HeadBeta t u -> u ↠ᵝ v.
Proof.
  intro H. induction H as [t | t w v Hstep Hpath IH]; intros Hv u HB.
  - destruct (head_beta_application _ _ HB) as [f [x Heq]].
    exfalso. exact (Hv f x Heq).
  - destruct (head_beta_step _ _ HB _ Hstep) as [Hdone | [u' [Hremain Hu]]].
    + eapply rtc_trans; eassumption.
    + eapply rtc_trans; [exact Hu |].
      apply IH; assumption.
Qed.

Theorem head_beta_spine_product {n} (A x B : Term nat n)
  (M C : Term nat (S n)) xs :
  apps (app (lam A M) x) xs ↠ᵝ Π B C ->
  apps (subst M x) xs ↠ᵝ Π B C.
Proof.
  intro H. eapply head_beta_postponement; [exact H | |].
  - intros; discriminate.
  - apply head_beta_apps, head_beta.
Qed.

Theorem head_beta_spine_lambda {n} (A x B : Term nat n)
  (M C : Term nat (S n)) xs :
  apps (app (lam A M) x) xs ↠ᵝ lam B C ->
  apps (subst M x) xs ↠ᵝ lam B C.
Proof.
  intro H. eapply head_beta_postponement; [exact H | |].
  - intros; discriminate.
  - apply head_beta_apps, head_beta.
Qed.

Lemma head_beta_is_step {n} (M N : Term nat n) :
  HeadBeta M N -> M →ᵝ N.
Proof. intro H. induction H; [apply step_beta | apply step_app_left; assumption]. Qed.

Lemma head_steps_reduction {n} (M N : Term nat n) :
  RTC (@HeadBeta n) M N -> M ↠ᵝ N.
Proof.
  apply rtc_map. intros M' N' H. apply head_beta_is_step, H.
Qed.

Theorem head_steps_postponement {n} (M N V : Term nat n) :
  RTC (@HeadBeta n) M N -> M ↠ᵝ V ->
  (forall f x, V <> app f x) -> N ↠ᵝ V.
Proof.
  intro H. induction H; intros HM HV; [exact HM |].
  apply IHRTC; [|exact HV].
  eapply head_beta_postponement; eassumption.
Qed.

Lemma head_steps_apps {n} (xs : list (Term nat n)) M N :
  RTC (@HeadBeta n) M N ->
  RTC (@HeadBeta n) (apps M xs) (apps N xs).
Proof.
  intro H. induction H; [reflexivity |].
  eapply rtc_step; [apply head_beta_apps; exact H | exact IHRTC].
Qed.

Print Assumptions head_beta_step.
Print Assumptions head_beta_postponement.
Print Assumptions head_beta_spine_product.
Print Assumptions head_beta_spine_lambda.
Print Assumptions head_beta_is_step.
Print Assumptions head_steps_reduction.
Print Assumptions head_steps_postponement.
Print Assumptions head_steps_apps.

End HilbertHeadReduction.
