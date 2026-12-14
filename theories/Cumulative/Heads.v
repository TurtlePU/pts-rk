From Equations Require Import Equations.
From PTSrk.PTS Require Import SN DefEq.

(** Rigid heads of convertible types. *)
Lemma var_app_step {n} (i : Fin n) (x y : Term nat n) :
  var i $ x →ᵝ y -> exists z, y = var i $ z /\ x →ᵝ z.
Proof. intro h. dependent elimination h; eauto. match goal with s : step _ _ (var _) _ |- _ => inversion s end. Qed.
Lemma var_app_path {n} (i : Fin n) (x y : Term nat n) :
  var i $ x ↠ᵝ y -> exists z, y = var i $ z /\ x ↠ᵝ z.
Proof.
  intro h. depind h.
  - eexists. split; reflexivity.
  - match goal with st : step _ _ (app (var _) _) _ |- _ =>
      apply var_app_step in st as [v [-> xv]] end.
    destruct (IHh _ _ _ eq_refl) as [last [-> zv]].
    exists last. split; eauto with red.
Qed.
Lemma var_app_inj {n} (i : Fin n) (x y : Term nat n) :
  var i $ x =ᵝ var i $ y -> x =ᵝ y.
Proof.
  rewrite !def_equiv_prop. intros [v [hx hy]].
  apply var_app_path in hx as [p [-> hp]].
  apply var_app_path in hy as [q [eq hq]]. injection eq as eq.
  subst. eauto.
Qed.
Lemma app_not_product {n} (i : Fin n) (x A : Term nat n) B :
  ~ (var i $ x =ᵝ Π A B).
Proof. rewrite def_equiv_prop. intros [v [hx hp]].
  apply var_app_path in hx as [p [-> _]].
  apply rtc_Π_repr in hp as [? [? eq]]. discriminate.
Qed.
Lemma sort_reduct {n} r (v : Term nat n) : 𝓤 r ↠ᵝ v -> v = 𝓤 r.
Proof. intro h. inversion h; subst; auto. inversion H. Qed.
Lemma sort_not_product {n} r (A : Term nat n) B : ~ (𝓤 r =ᵝ Π A B).
Proof. rewrite def_equiv_prop. intros [v [hv hp]].
  apply sort_reduct in hv as ->. apply rtc_Π_repr in hp as [? [? eq]]. discriminate.
Qed.
Lemma sort_not_app {n} r (i : Fin n) (x : Term nat n) : ~ (𝓤 r =ᵝ var i $ x).
Proof. rewrite def_equiv_prop. intros [v [hv hp]].
  apply sort_reduct in hv as ->. apply var_app_path in hp as [? [eq _]]. discriminate.
Qed.

Lemma head_result {n} (t : Term nat n) : SN t ->
  exists v, t ↠ᵝ v /\ (Atomic v \/ exists A b, v = lam A b).
Proof.
  induction 1.
  - exists t. split; [constructor | left; apply strong_neutral_weakening; assumption].
  - eexists. split; [apply rtc_refl | right; do 2 eexists; reflexivity].
  - destruct IHSN as [v [hv hv']]. exists v. split; [|exact hv'].
    eapply rtc_step; [eapply reduction_weakening; eassumption | exact hv].
Qed.
