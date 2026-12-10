Require Import Stdlib.Relations.Relations.
From PTSrk.PTS Require Export Reduction.
From PTSrk.PTS Require Import Confluence.

Definition def_equiv L n: relation (Term L n) :=
  EquivClosure (step L n).
Infix "=ᵝ" := (def_equiv _ _)
  (at level 50, no associativity).

Theorem def_equiv_prop {L n} (t t': Term L n):
  t =ᵝ t' <-> exists u, t ↠ᵝ u /\ t' ↠ᵝ u.
Proof. split.
- intro H. induction H. eauto with red.
  inversion H as [x' y' H1 | y' x' H1]; subst;
  destruct IHRTC as [u [H2 H3]]; eauto with red.
  apply rtc_in in H1.
  destruct (step_diamond _ _ _ H1 H2) as [v []].
  eauto with red.
- destruct 1 as [u []]. transitivity u;
  unfold def_equiv; eauto with ar.
Qed.

Lemma equiv_𝓤_inversion {L n} ℓ ℓ':
  def_equiv L n (𝓤 ℓ) (𝓤 ℓ') -> ℓ = ℓ'.
Proof.
  rewrite def_equiv_prop. intros [u [H H']].
  apply rtc_𝓤_repr in H, H'. subst. inversion H'. easy.
Qed.

Lemma equiv_Π_inversion {L n} (T T': Term L n)
  (U U': Term L (S n)):
  Π T U =ᵝ Π T' U' -> T =ᵝ T' /\ U =ᵝ U'.
Proof.
  setoid_rewrite def_equiv_prop. intros [u [H1 H2]].
  rtc_Π_repr H1. apply rtc_Π_inversion in H1, H2.
  intuition; eauto.
Qed.

Lemma equiv_sub {L n} (f: Term L (S n))
  (t t': Term L n):
  t =ᵝ t' -> f ◁ t =ᵝ f ◁ t'.
Proof.
  setoid_rewrite def_equiv_prop.
  intros [u []]. eauto using rtc_sub.
Qed.

Lemma rename_equiv {L m n}
  (f: Fin m -> Fin n) (t t': Term L m):
  t =ᵝ t' -> rename f t =ᵝ rename f t'.
Proof.
  intro. eapply eq_unmap, eq_map.
  apply rename_step. assumption.
Qed.

Lemma replace_equiv {L m n}
  (f: Fin m -> Term L n) (t t': Term L m):
  t =ᵝ t' -> replace f t =ᵝ replace f t'.
Proof.
  intro. eapply eq_unmap, eq_map.
  apply replace_step. assumption.
Qed.
