From Stdlib Require Import PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Ranks.
From PTSrk.PTS Require Import SN.
Require Import PTSrk.Cumulative.Rules PTSrk.Cumulative.Heads.
From PTSrk.Cumulative Require RankTest Low.

(** W is injective up to beta and puts its arguments of either rank 1 or 2
    into a common sort. *)
Definition wrap {n} (X : Term nat n) := Π P (shift X).
Definition family {n} : Term nat n := Π (𝓤 2) (𝓤 0).
Definition premise {n} (i : Fin n) : Term nat n :=
  Π (𝓤 2) (var (fsucc i) $ wrap (var fzero)).
Definition claim : Term nat 0 :=
  Π family (Π (premise fzero) (var (fsucc fzero) $ wrap P)).
Definition witness : Term nat 0 := lam family (lam (premise fzero) (var fzero $ P)).

Ltac sort_old := apply typ_𝓤; reflexivity.
Ltac old_pi a b := eapply (@typ_Π nat RankSorts) with (ℓₜ:=a) (ℓᵤ:=b);
  [ | | reflexivity ].
Lemma family_formed {n} (G : Ctx nat n) : old G family (𝓤 1).
Proof. old_pi 0 0; sort_old. Qed.
Lemma P_formed {n} (G : Ctx nat n) : old G P (𝓤 1).
Proof. old_pi 0 0; sort_old. Qed.
Lemma wrap_var {n} (G : Ctx nat n) :
  old (G & 𝓤 2) (wrap (var fzero)) (𝓤 2).
Proof. old_pi 1 2; [apply P_formed | exact (@typ_var nat RankSorts _ (G & 𝓤 2 & P) (fsucc fzero))]. Qed.
Lemma wrap_P {n} (G : Ctx nat n) : old G (wrap P) (𝓤 2).
Proof. old_pi 1 1; apply P_formed. Qed.
Lemma premise_formed : old (ε & family) (premise fzero) (𝓤 1).
Proof.
  old_pi 0 0; [sort_old |].
  exact (@typ_app nat RankSorts _ (ε & family & 𝓤 2) _ (𝓤 0) _ (𝓤 2)
          (typ_var (fsucc fzero)) (wrap_var _)).
Qed.
Definition G := ε & family & premise fzero.
Lemma claim_formed : old ε claim (𝓤 2).
Proof.
  old_pi 1 2; [apply family_formed |].
  old_pi 1 0; [apply premise_formed |].
  exact (@typ_app nat RankSorts _ G _ (𝓤 0) _ (𝓤 2)
          (typ_var (fsucc fzero)) (wrap_P _)).
Qed.
Lemma cumulative_witness : extended ε witness claim.
Proof.
  apply typ_λ with (ℓ:=1); [apply embed, family_formed |].
  apply typ_λ with (ℓ:=1); [apply embed, premise_formed |].
  exact (@typ_app nat cumulative _ G _
    (var (fsucc (fsucc fzero)) $ wrap (var fzero)) _ (𝓤 2)
    (typ_var fzero) (proj2 (product_spectrum G 2) ltac:(lia))).
Qed.

(** In the two-assumption context the only variable heads are F and h.
    These four alternatives are closed under every well-typed application. *)
Definition possible {n} (Γ : Ctx nat n) (i : Fin n) (T : Term nat n) :=
  (exists r, T =ᵝ 𝓤 r) \/ T =ᵝ family \/ T =ᵝ premise i \/
  (exists X, old Γ X (𝓤 2) /\ T =ᵝ var i $ wrap X).

Lemma atomic_types {n} (t : Term nat n) (at_head : Atomic t) :
  forall Γ i, (forall j, Γ !! j = family \/ Γ !! j = premise i) ->
  forall T, old Γ t T -> possible Γ i T.
Proof. exact (RankTest.atomic_types RankSorts 1 eq_refl t at_head). Qed.

Definition f : Fin 2 := fsucc fzero.
Lemma environment_wf : @wf nat RankSorts _ G.
Proof. unfold G. eapply wf_cons; [eapply wf_cons; [constructor | apply family_formed] | apply premise_formed]. Qed.

Theorem old_empty t : ~ old ε t claim.
Proof.
  intro ht. unfold claim in ht.
  pose proof (Low.opened RankSorts _ _ _ _ (Low.opened RankSorts _ _ _ _ ht)) as body.
  destruct (RankTest.recover RankSorts 1 eq_refl RankSorts_total environment_wf
    P _ (Ranks.main_lemma _ _ _ environment_wf body) body) as [X [typeX same]].
  pose proof (@type_stability nat _ RankSorts RankSorts_total RankSorts_fun G
    _ _ _ _ (P_formed G) typeX environment_wf same) as impossible.
  apply equiv_𝓤_inversion in impossible. discriminate.
Qed.

Theorem strict_inhabitation :
  old ε claim (𝓤 2) /\ (exists t, extended ε t claim) /\ ~ exists t, old ε t claim.
Proof. split; [apply claim_formed |]. split; [exists witness; apply cumulative_witness |].
  intros [t h]. exact (old_empty t h).
Qed.

Print Assumptions strict_inhabitation.
