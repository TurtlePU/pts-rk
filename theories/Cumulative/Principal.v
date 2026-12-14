From Stdlib Require Import PeanoNat Lia.
From PTSrk Require Import Ranks.
Require Import PTSrk.Cumulative.Rules.

(** Formation without applications or abstractions. A variable may depend on
    its context through a declared classifier convertible to a literal sort. *)
Inductive formation : forall {n}, Ctx nat n -> Term nat n -> nat -> Prop :=
| leaf {n} (G : Ctx nat n) j : formation G (𝓤 j) 0
| parameter {n} (G : Ctx nat n) i j :
    (G !! i) =ᵝ 𝓤 j -> formation G (var i) j
| product {n} (G : Ctx nat n) A B a b :
    formation G A a -> formation (G & A) B b ->
    formation G (Π A B) (Nat.max (S a) b).

Lemma principal_old {n} G (A : Term nat n) r : formation G A r -> old G A (𝓤 r).
Proof.
  induction 1.
  - apply typ_𝓤; reflexivity.
  - eapply typ_conv; [apply typ_var | apply typ_𝓤 with (ℓ':=0); reflexivity | assumption].
  - eapply typ_Π; [exact IHformation1 | exact IHformation2 | reflexivity].
Qed.

Definition admits {n} (A : Term nat n) r k :=
  match A with Π _ _ => r <= k | _ => k = r end.

Theorem principal_spectrum {n} G (A : Term nat n) r :
  formation G A r -> forall k, extended G A (𝓤 k) <-> admits A r k.
Proof.
  induction 1; intro k; cbn [admits].
  - split; [apply sort_rigid | intros ->; apply typ_𝓤; reflexivity].
  - split.
    + intro h. apply (@equiv_𝓤_inversion nat n k j).
      etransitivity; [exact (var_inversion cumulative _ _ h) | assumption].
    + intros ->. eapply typ_conv; [apply typ_var | apply typ_𝓤 with (ℓ':=0); reflexivity | assumption].
  - split.
    + intro h. destruct (Π_inversion cumulative _ _ _ h) as [x [y [z [rule' [dom [cod eq]]]]]].
      change (Nat.max (S x) y <= z) in rule'. apply equiv_𝓤_inversion in eq.
      apply IHformation1 in dom. apply IHformation2 in cod.
      assert (forall m (t : Term nat m) p q, admits t p q -> p <= q) as lower
        by (intros m t; destruct t; cbn [admits]; lia).
      pose proof (lower _ _ _ _ dom). pose proof (lower _ _ _ _ cod). lia.
    + intro bound. eapply typ_Π with (ℓₜ:=a) (ℓᵤ:=b);
        [apply embed, principal_old; exact H | apply embed, principal_old; exact H0 | exact bound].
Qed.

Print Assumptions principal_old.
Print Assumptions principal_spectrum.

(** With all sort axioms the only rigid formation case is the variable. *)
Definition admits_full {n} (A : Term nat n) r k :=
  match A with var _ => k = r | _ => r <= k end.

Theorem principal_full {n} G (A : Term nat n) r :
  formation G A r -> forall k, Full.extended G A (𝓤 k) <-> admits_full A r k.
Proof.
  induction 1; intro k; cbn [admits_full].
  - split; [intros; lia | intros; apply typ_𝓤; exact I].
  - split.
    + intro h. apply (@equiv_𝓤_inversion nat n k j).
      etransitivity; [exact (var_inversion Full.cumulative _ _ h) | assumption].
    + intros ->. eapply typ_conv; [apply typ_var | apply typ_𝓤 with (ℓ':=0); exact I | assumption].
  - split.
    + intro h. destruct (Π_inversion Full.cumulative _ _ _ h)
        as [x [y [z [rule' [dom [cod eq]]]]]].
      change (Nat.max (S x) y <= z) in rule'. apply equiv_𝓤_inversion in eq.
      apply IHformation1 in dom. apply IHformation2 in cod.
      assert (forall m (t : Term nat m) p q, admits_full t p q -> p <= q) as lower
        by (intros m t; destruct t; cbn [admits_full]; lia).
      pose proof (lower _ _ _ _ dom). pose proof (lower _ _ _ _ cod). lia.
    + intro bound. eapply typ_Π with (ℓₜ:=a) (ℓᵤ:=b);
        [apply Full.embed, principal_old; exact H | apply Full.embed, principal_old; exact H0 | exact bound].
Qed.

Print Assumptions principal_full.
