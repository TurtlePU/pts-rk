From Stdlib Require Import PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk.PTS Require Import SN.
From PTSrk.Cumulative Require Export RankView ChurchIteration.
From PTSrk.Cumulative Require Import Canonicity Heads.

Module BySort (Law : SortLaw).
Module View := RankView.BySort Law.
Import View View.Spec.
Local Existing Instance cumulative.
Local Existing Instance cumulative_total.

Ltac lookup_var := try unfold extended; cbn [shift rename]; match goal with
  |- @typ nat _ _ ?G (var ?x) _ => exact (@typ_var nat cumulative _ G x) end.

(** Simultaneously substitute for the input numeral and all the local
    variables. The target will retain three free variables X, s, z. *)
Definition fits {n m} (G : Ctx nat n) (D : Ctx nat m) (r : Fin n -> Term nat m) :=
  forall x, extended D (r x) (replace r (G !! x)).

Lemma fits_under {n m} (G : Ctx nat n) (D : Ctx nat m) (r : Fin n -> Term nat m) A :
  fits G D r -> fits (G & A) (D & replace r A) (transpose r).
Proof.
  intros h x. dependent elimination x as [fzero | fsucc x].
  - change (extended (D & replace r A) (var fzero) (replace (transpose r) (shift A))).
    unfold shift. rewrite replace_rename.
    change (extended (D & replace r A) (var fzero) (replace (fun x => shift (r x)) A)).
    unfold shift. rewrite <- rename_replace. lookup_var.
  - change (extended (D & replace r A) (shift (r x)) (replace (transpose r) (shift (G !! x)))).
    unfold shift. rewrite replace_rename.
    change (extended (D & replace r A) (shift (r x)) (replace (fun i => shift (r i)) (G !! x))).
    unfold shift. rewrite <- rename_replace. apply weakening, h.
Qed.

Lemma instance_type {n} (G : Ctx nat n) t T :
  extended G t T -> forall m (D : Ctx nat m) r,
  fits G D r -> extended D (replace r t) (replace r T).
Proof.
  intros h. induction h; intros m D r e; cbn [replace].
  - constructor. assumption.
  - econstructor; [apply IHh1 | apply IHh2, fits_under | ]; assumption.
  - apply e.
  - econstructor; [eapply IHh1 | apply IHh2, fits_under]; assumption.
  - rewrite replace_subst. eapply typ_app; [apply IHh1 | apply IHh2]; assumption.
  - eapply typ_conv; [apply IHh1 | apply IHh2 | apply replace_equiv]; assumption.
Qed.

Lemma plug {n m} (r : Fin n -> Term nat m) b u :
  replace (transpose r) b ◁ u = replace (fin_match u r) b.
Proof.
  unfold subst. rewrite replace_replace. apply replace_ext. intro x.
  dependent elimination x as [fzero | fsucc x]; [reflexivity |].
  change (shift (r x) ◁ u = r x). unfold subst, shift.
  rewrite replace_rename. apply replace_var.
Qed.

Lemma shift_plug {n} (A u : Term nat n) : shift A ◁ u = A.
Proof. unfold subst, shift. rewrite replace_rename. apply replace_var. Qed.

Lemma app_congr {n} (t v a : Term nat n) : t =ᵝ v -> t $ a =ᵝ v $ a.
Proof. intro e. cong_simple. assumption. Qed.

Definition obj := Term nat 3.
Definition X : obj := var (fsucc (fsucc fzero)).
Definition next : obj := var (fsucc fzero).
Definition seed : obj := var fzero.
Definition count d := times d next seed.
Definition probe j : Ctx nat 3 :=
  ε & 𝓤 j & endo (var fzero) & var (fsucc fzero).

Lemma probe_wf j : wf (probe j).
Proof.
  unfold probe.
  eapply wf_cons with (ℓ:=j); [|lookup_var].
  eapply wf_cons with (ℓ:=S j).
  - eapply wf_cons with (ℓ:=0); [constructor | apply typ_𝓤; apply Law.ground].
  - eapply typ_Π with (ℓₜ:=j) (ℓᵤ:=j); [lookup_var | lookup_var |].
    change (Nat.max (S j) j <= S j). lia.
Qed.

(** A test follows a typed elimination spine all the way to X. The type
    argument is the classifier supplied by the derivation. No uniqueness
    of typing is assumed. *)
Inductive sees j : obj -> obj -> obj -> Prop :=
| done T t : T =ᵝ X -> sees j T t t
| more T t A B u w :
    T =ᵝ Π A B -> extended (probe j) u A ->
    sees j (B ◁ u) (t $ u) w -> sees j T t w.

Definition tracks j T t d := forall w, sees j T t w -> w =ᵝ count d.
Definition small j T := exists r, r <= j /\ rank_view (probe j) T r.

Lemma sees_convert j T t w : sees j T t w ->
  forall V v, V =ᵝ T -> v =ᵝ t -> exists w', sees j V v w' /\ w' =ᵝ w.
Proof.
  induction 1; intros V v a b.
  - exists v. split; [apply done; etransitivity; eassumption | assumption].
  - destruct (IHsees _ (v $ u) (rtc_refl _ _) (app_congr _ _ _ b))
      as [w' [hw he]].
    exists w'. split; [eapply more; [etransitivity | | ] | ]; eassumption.
Qed.

Lemma tracks_conv j T t d V v :
  tracks j T t d -> T =ᵝ V -> t =ᵝ v -> tracks j V v d.
Proof.
  intros h e f w hw. destruct (sees_convert _ _ _ _ hw T t e f) as [w' [a b]].
  transitivity w'; [symmetry; exact b | apply h; exact a].
Qed.

Lemma small_conv j T V : small j T -> T =ᵝ V -> small j V.
Proof.
  intros [r [a [U [b c]]]] e. exists r. split; [assumption |].
  exists U. split; [symmetry in e; etransitivity; eassumption | assumption].
Qed.

Lemma product_ranks j A B r :
  rank_view (probe j) (Π A B) r ->
  (exists a, a < r /\ rank_view (probe j) A a) /\
  (forall u, extended (probe j) u A ->
     exists b, b <= r /\ rank_view (probe j) (B ◁ u) b).
Proof.
  intro h. destruct (product_view _ A B r (probe_wf j) h)
    as [C [D [a [b [ac [bd [ar [br [hc [hd _]]]]]]]]]].
  split.
  - exists a. split; [assumption | exists C; auto].
  - intros u hu. exists b. split; [assumption |]. exists (D ◁ u). split.
    + apply replace_equiv. assumption.
    + eapply substitution_lemma with (U:=C) (T:=𝓤 b); [exact hd |].
      eapply typ_conv; eassumption.
Qed.

Lemma at_X j T t w : sees j T t w ->
  forall r, rank_view (probe j) T r -> j <= r.
Proof.
  induction 1; intros r h.
  - destruct h as [V [e tv]].
    assert (V =ᵝ X) as eq by (symmetry in e; etransitivity; eassumption).
    apply def_equiv_prop in eq as [u [p q]]. apply var_reduct in q as ->.
    pose proof (@subject_reduction' nat _ _ cumulative cumulative_total V _ _ tv (probe_wf j) p) as tx.
    pose proof (var_inversion cumulative _ _ tx) as a.
    change (𝓤 r =ᵝ @𝓤 nat 3 j) in a. apply equiv_𝓤_inversion in a. lia.
  - destruct h as [V [e tv]].
    assert (rank_view (probe j) (Π A B) r) as hp.
    { exists V. split; [symmetry in H; etransitivity; eassumption | assumption]. }
    destruct (proj2 (product_ranks j A B r hp) u H0) as [b [br hb]].
    specialize (IHsees b hb). lia.
Qed.

Lemma invisible j T r : r < j -> rank_view (probe j) T r ->
  forall t d, tracks j T t d.
Proof. intros lt h t d w a. pose proof (at_X _ _ _ _ a r h). lia. Qed.

Lemma rigid_track j T t d : T =ᵝ X -> t =ᵝ count d -> tracks j T t d.
Proof.
  intros a b w h. inversion h; subst; [assumption |].
  exfalso. eapply variable_not_product. unfold X in a.
  symmetry in a. etransitivity; eassumption.
Qed.

Lemma sort_track j T t d r : T =ᵝ 𝓤 r -> tracks j T t d.
Proof.
  intros a w h. inversion h; subst; exfalso.
  - eapply variable_not_sort. unfold X in *. symmetry in H. etransitivity; eassumption.
  - eapply sort_not_product. symmetry in a. etransitivity; eassumption.
Qed.
End BySort.

Include BySort GroundOnly.
