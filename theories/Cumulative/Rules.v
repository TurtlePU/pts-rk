From Stdlib Require Import PeanoNat Lia.
From PTSrk Require Import Ranks.
From PTSrk.PTS Require Export Preservation.

Definition old {n} := @typ nat RankSorts n.

(** Normalization and the numerical upper bound use no upper bound on
    the sorts of a sort. Both concrete instances below share those proofs. *)
Module Type SortLaw.
  Parameter allowed : nat -> nat -> Prop.
  Parameter ground : forall i, allowed i 0.
End SortLaw.

Module GroundOnly <: SortLaw.
  Definition allowed (_ j : nat) := j = 0.
  Definition ground (i : nat) : allowed i 0 := eq_refl.
End GroundOnly.

Module AllSorts <: SortLaw.
  Definition allowed (_ _ : nat) := True.
  Definition ground (i : nat) : allowed i 0 := I.
End AllSorts.

Module WithSorts (Law : SortLaw).
Definition cumulative : Sort_sig nat :=
  {| axiom := Law.allowed;
     rule := fun a b c => Nat.max (S a) b <= c |}.

Definition cumulative_total : @Sort_total_sig nat cumulative.
Proof.
  constructor.
  - intros. exists 0. apply Law.ground.
  - intros a b. exists (Nat.max (S a) b). apply Nat.le_refl.
Qed.

Definition extended {n} := @typ nat cumulative n.

Theorem embed {n} G (t T : Term nat n) : old G t T -> extended G t T.
Proof.
  intros h. induction h; unfold extended in *; eauto using typ.
  - apply typ_𝓤. cbn in *. subst. apply Law.ground.
  - eapply typ_Π; [eassumption | eassumption | ].
    cbn in *. subst. reflexivity.
Qed.
End WithSorts.

Include WithSorts GroundOnly.
#[export] Existing Instance cumulative_total.
Module Full := WithSorts AllSorts.

Theorem extend {n} G (t T : Term nat n) : extended G t T -> Full.extended G t T.
Proof.
  intros h. induction h; unfold Full.extended in *; eauto using typ.
  apply typ_𝓤. exact I.
Qed.

Definition P {n} : Term nat n := Π (𝓤 0) (𝓤 0).

Lemma sort_rigid {n} G i j :
  extended (n:=n) G (𝓤 i) (𝓤 j) -> j = 0.
Proof.
  intros h. destruct (𝓤_inversion cumulative _ _ h) as [k [-> e]].
  exact (equiv_𝓤_inversion _ _ e).
Qed.

Lemma product_spectrum {n} (G : Ctx nat n) j :
  extended G P (𝓤 j) <-> 1 <= j.
Proof.
  split.
  - intros h. destruct (Π_inversion cumulative _ _ _ h)
      as [a [b [c [bound [ha [hb eq]]]]]].
    apply equiv_𝓤_inversion in eq. change (Nat.max (S a) b <= c) in bound.
    lia.
  - intros h. eapply typ_Π with (ℓₜ:=0) (ℓᵤ:=0);
      try (apply typ_𝓤; reflexivity). exact h.
Qed.

Lemma old_product_rank {n} (G : Ctx nat n) j : old G P (𝓤 j) -> j = 1.
Proof.
  assert (p : old G P (𝓤 1)).
  { eapply typ_Π with (ℓₜ:=0) (ℓᵤ:=0); try (apply typ_𝓤); reflexivity. }
  intros h. apply (@equiv_𝓤_inversion nat n j 1).
  exact (@uniqueness_of_typing nat n RankSorts RankSorts_fun G P _ _ h p).
Qed.

Print Assumptions embed.
Print Assumptions product_spectrum.
Print Assumptions old_product_rank.
