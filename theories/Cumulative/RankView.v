From Stdlib Require Import PeanoNat Lia.
Require Export PTSrk.Cumulative.Rules.

Module BySort (Law : SortLaw).
Module Spec := WithSorts Law.
Import Spec.
Local Existing Instance cumulative.
Local Existing Instance cumulative_total.

(** A type has a representative at the indicated rank. Expansion of the
    subject need not preserve its available ranks. *)
Definition rank_view {n} (G : Ctx nat n) (T : Term nat n) r :=
  exists V, T =ᵝ V /\ extended G V (𝓤 r).

Lemma product_view {n} (G : Ctx nat n) A B r :
  @wf nat cumulative _ G -> rank_view G (Π A B) r ->
  exists A' B' a b,
    A =ᵝ A' /\ B =ᵝ B' /\ a < r /\ b <= r /\
    extended G A' (𝓤 a) /\ extended (G & A') B' (𝓤 b) /\
    extended G (Π A' B') (𝓤 r).
Proof.
  intros wfG [V [eq hv]]. apply def_equiv_prop in eq as [W [p v]].
  destruct (rtc_Π_repr _ _ _ p) as [A' [B' ->]].
  pose proof (@subject_reduction' nat _ G cumulative cumulative_total _ _ _ hv wfG v) as hp.
  destruct (Π_inversion cumulative _ _ _ hp) as [a [b [k [bound [ha [hb e]]]]]].
  apply equiv_𝓤_inversion in e. change (Nat.max (S a) b <= k) in bound.
  destruct (rtc_Π_inversion _ _ _ _ p) as [da db].
  exists A', B', a, b. split.
  - apply def_equiv_prop. exists A'. split; [exact da | constructor].
  - split.
    + apply def_equiv_prop. exists B'. split; [exact db | constructor].
    + repeat split; try assumption; lia.
Qed.
End BySort.

Include BySort GroundOnly.
