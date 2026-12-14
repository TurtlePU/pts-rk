(** Strong normalization for upward product formation. Adapted from
    PTSrk.Ranks. The induction tracks rank_view through conversion. *)
From Stdlib Require Import PeanoNat Lia.
From Stdlib.Arith Require Import Wf_nat.
From Equations Require Import Equations.
From PTSrk.PTS Require Import Preservation SN.
Require Import PTSrk.Cumulative.RankView.

Module BySort (Law : SortLaw).
Module View := RankView.BySort Law.
Import View View.Spec.
Local Existing Instance cumulative.
Local Existing Instance cumulative_total.

Definition AL r := (* Application lemma *)
  forall n (Γ: Ctx nat n) f t T U,
  Γ ⊢ f ⇐ Π T U -> Γ ⊢ t ⇐ T -> Γ ⊢ Π T U ⇐ 𝓤 r ->
  wf Γ -> SN f -> SN t -> SN (f $ t).

Definition SL_skel m n r (t: Term nat (S m + n)) P
  : Prop :=
  forall Γ: Ctx nat (S m + n),
  rank_view (shrink Γ) (squeeze Γ) r -> wf Γ ->
  forall T: Term nat (S m + n), Γ ⊢ t ⇐ T ->
  forall u: Term nat n, shrink Γ ⊢ u ⇐ squeeze Γ ->
  SN u -> P Γ T u.

Definition SL r := (* Substitution lemma *)
  forall m n t, SN t ->
  SL_skel m n r t (fun _ _ u => SN (t ◁ᵢ u)).


Lemma SL_to_AL:
  forall r, (forall j, j < r -> SL j) -> AL r.
Proof. unfold AL. intros r X. intros. induction H2.
- auto using SN_SNx, SNx.
- eapply SN_WHR. constructor; auto.
  destruct (Π_inversion cumulative _ _ _ H1)
    as [a [b [c [bound [ha [hb eq]]]]]].
  apply equiv_𝓤_inversion in eq. change (Nat.max (S a) b <= c) in bound.
  destruct (λ_inversion cumulative _ _ _ H) as [l [B [ann [body eqpi]]]].
  apply equiv_Π_inversion in eqpi as [dom cod].
  eapply (X a) with (m := 0) (Γ := Γ & _) (T := B).
  + lia.
  + assumption.
  + simpl. eexists. split; [symmetry; exact dom | exact ha].
  + eauto using wf.
  + exact body.
  + simpl. eapply typ_conv; eassumption.
  + assumption.
- eapply SN_WHR. constructor. apply H2.
  apply IHSN with (Γ := Γ) (T := T) (U := U); auto.
  apply subject_reduction with (t := t0);
  auto using reduction_weakening.
Qed.

Definition SL_ind_hyp
  r (P: forall m n, Term nat (S m + n) ->
    Ctx nat (S m + n) -> Term nat (S m + n) ->
    Term nat n -> Prop)
  k (t: Term nat k) :=
  forall m n t' (H: k = S m + n),
  eq_rect _ _ t _ H = t' ->
  SL_skel m n r t' (P m n t').

Definition SL_SN_Ind_hyp r :=
  SL_ind_hyp r (fun _ _ t _ _ u => SN (t ◁ᵢ u)).


Lemma AL_to_SL:
  forall r, (forall s, s <= r -> AL s) -> SL r.
Proof. unfold SL, SL_skel. intros.
enough (HH: SL_SN_Ind_hyp r (S m + n) t).
{ apply HH with (Γ := Γ) (T := T) (H := eq_refl);
  auto. }
clear dependent Γ. clear dependent u.
pose proof H0 as HEND. clear H0 T.
apply sn_whr_snx with (P := SL_ind_hyp r
  (fun _ _ t Γ T u => SNx (t ◁ᵢ u) \/ SN (t ◁ᵢ u)
    /\ exists s, s <= r /\ rank_view Γ T s))
(P0 := SL_SN_Ind_hyp r)
(P1 := fun k t1 t2 =>
  forall m n (t1' t2': Term nat (S m + n))
  (H: k = S m + n), eq_rect _ _ t1 _ H = t1' ->
  eq_rect _ _ t2 _ H = t2' ->
  forall Γ, rank_view (shrink Γ) (squeeze Γ) r -> wf Γ ->
  forall T, Γ ⊢ t1' ⇐ T -> forall u: Term nat n,
  shrink Γ ⊢ u ⇐ squeeze Γ -> SN u ->
  WHR_SN (t1' ◁ᵢ u) (t2' ◁ᵢ u)
  /\ (SN (t2' ◁ᵢ u) -> SN (t1' ◁ᵢ u))
); unfold SL_SN_Ind_hyp, SL_ind_hyp, SL_skel;
auto; clear HEND; intros; subst; simpl;
try (simpl in H7).
- left. constructor.
- left. change (SNx (Π (T ◁ᵢ u) (U ◁ᵢ u))).
  typ_inversion H7. constructor.
  + apply H1 with (Γ := Γ) (T := 𝓤 ℓₜ) (H := eq_refl);
    auto.
  + apply (H3 (S m0) n1) with (Γ := Γ & T) (T := 𝓤 ℓᵤ)
    (H := eq_refl); eauto using wf.
- destruct (subst_at_var i u); destruct H0.
  + right. constructor.
    apply eq_rect with (rename up u). apply rename_SN.
    1-2: auto. exists r. constructor. reflexivity.
    destruct H2 as [V [eq sortV]].
    exists (rename (@up (S m0) n1) V). split.
    * etransitivity; [apply (var_inversion cumulative _ _ H3) |].
      rewrite H0. rewrite <- squeeze_prop.
      apply rename_equiv. exact eq.
    * apply unshrink_lemma with (T := 𝓤 r). exact sortV.
  + left. apply eq_rect with (var x). constructor. auto.
- pose proof H7 as HT. typ_inversion H7.
  assert (H3': SN (u ◁ᵢ u0)).
    { apply H3 with (Γ := Γ) (T := U) (H := eq_refl);
      auto. }
  assert (HH: SNx (t0 ◁ᵢ u0) \/ SN (t0 ◁ᵢ u0)
              /\ exists s, s <= r /\ rank_view Γ (Π U T0) s).
  { apply H1 with (H := eq_refl); auto. } destruct HH.
  + left. constructor; auto.
  + destruct H7 as [head [s [le_s view]]].
    destruct (product_view Γ U T0 s ltac:(assumption) view)
      as [A [B [a [b [dom [cod [lt_a [le_b [ann [fam prod]]]]]]]]]].
    assert (fn : Γ ⊢ t0 ⇐ Π A B).
    { eapply typ_conv; [eassumption | exact prod |]. transitivity (Π A T0); cong_simple; assumption. }
    assert (arg : Γ ⊢ u ⇐ A).
    { eapply typ_conv; eassumption. }
    right. split.
    * apply (H s le_s) with (Γ := Γ ◁ⁱ u0)
        (T := A ◁ᵢ u0) (U := (B : Term nat (S (S m0 + n1))) ◁ᵢ u0);
        auto.
      { change (Γ ◁ⁱ u0 ⊢ t0 ◁ᵢ u0 ⇐ Π A B ◁ᵢ u0).
        apply substitution_lemma_strong; auto. }
      { apply substitution_lemma_strong; auto. }
      { change (Γ ◁ⁱ u0 ⊢ Π A B ◁ᵢ u0 ⇐ 𝓤 s ◁ᵢ u0).
        apply substitution_lemma_strong; auto. }
      { apply wf_subst_at; auto. }
    * exists b. split; [lia |]. exists (B ◁ u). split.
      { etransitivity; [eassumption |]. apply replace_equiv. exact cod. }
      { apply substitution_lemma with (T := 𝓤 b) (U := A); auto. }
- assert (HH: SNx (t0 ◁ᵢ u) \/ SN (t0 ◁ᵢ u)
              /\ exists s, s <= r /\ rank_view Γ T s).
              { apply H1 with (H := eq_refl); auto. }
  destruct HH; [ constructor | destruct H2 ]; auto.
- typ_inversion H7. apply SN_λ.
  + apply H1 with (Γ := Γ) (T := 𝓤 ℓ) (H := eq_refl);
    auto.
  + change (SN (t0 ◁ᵢ u)).
    apply H3 with (Γ := Γ & T) (T := U) (H := eq_refl);
    eauto using wf.
- apply H1 with (t2' := u) (Γ := Γ) (T := T)
  (H := eq_refl); auto.
  apply H3 with (Γ := Γ) (T := T) (H := eq_refl); auto.
  apply subject_reduction with (t := t0);
  auto using reduction_weakening.
- simpl in H8. typ_inversion H8. typ_inversion H4.
  assert (wh: WHR_SN
    ([U ◁ᵢ u0] (t0 ◁ᵢ u0) $ (u ◁ᵢ u0))
    (t0 ◁ u ◁ᵢ u0)
  ). { unfold subst_at. rewrite replace_subst.
       apply WHR_SN_here.
       - apply H1 with (Γ := Γ) (T := 𝓤 ℓ)
         (H := eq_refl); auto.
       - apply H3 with (Γ := Γ) (T := U0)
         (H := eq_refl); auto.
     }
  eauto using SN_WHR.
- simpl in H6. typ_inversion H6.
  assert (HH: WHR_SN (t0 ◁ᵢ u0) (t' ◁ᵢ u0)
          /\ (SN (t' ◁ᵢ u0) -> SN (t0 ◁ᵢ u0))).
        { apply H1 with (Γ := Γ) (T := Π U T0)
          (H := eq_refl); auto. }
  destruct HH.
  eauto using SN_WHR, WHR_SN_there.
Qed.


Corollary AL_holds: forall r, AL r.
Proof.
enough (H: forall r, AL r /\ SL r).
  { intro. destruct (H r). auto. }
induction r using (well_founded_induction lt_wf).
assert (HAL: AL r). apply SL_to_AL.
- intros. specialize (H j). intuition.
- split. auto. apply AL_to_SL. intros. inversion H0.
  auto. subst. apply le_n_S in H1. specialize (H s).
  intuition.
Qed.

Lemma main_lemma {n} Γ (t T: Term nat n):
  wf Γ -> Γ ⊢ t ⇐ T -> SN t.
Proof. intros X H. induction H;
try solve [constructor; constructor]; auto.
- apply SN_SNx. eauto using SNx, wf.
- apply SN_λ; eauto using wf.
- pose proof H. apply type_is_correct in H; auto.
  destruct H. pose proof (AL_holds x) as H2.
  unfold AL in H2.
  apply H2 with (Γ := Γ) (T := U) (U := T); auto.
Qed.

Theorem strong_normalization {n} Γ (t T: Term nat n):
  wf Γ -> Γ ⊢ t ⇐ T -> sn t.
Proof. eauto using SN_soundness, main_lemma. Qed.
End BySort.

Include BySort GroundOnly.
Module Unrestricted := BySort AllSorts.

Print Assumptions strong_normalization.
