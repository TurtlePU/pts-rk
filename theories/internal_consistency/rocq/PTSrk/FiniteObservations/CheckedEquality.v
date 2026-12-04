(** The equality instruction accepted by the original checker carries the
    location and orientation of each beta edge. Charge each edge once. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  StructuralCodes CertificateSerialization CertificateConversionBounds.
From PTSrk.FiniteObservations Require Import FiniteObservations.
Import NativeProofCodes.NativeProofCodes.

Import CertificateConversionBounds.CertificateConversionBounds.

Lemma written_edges {n} (p : EqualityCode n) :
  rounds p <= code_size (encode_equality p).
Proof.
  induction p; cbn [rounds encode_equality code_size] in *; lia.
Qed.

Section Selected.
Variable selected : nat.

Definition along {n} (d : nat) (M N : Term nat n) :=
  forall E q k, funded E -> observe selected M E q k ->
    exists j, observe selected N E q j /\ 8*j <= (8*k)^(2^d).

Lemma along_zero {n} (M : Term nat n) : along 0 M M.
Proof. intros E q k P H; exists k; split; auto; simpl; lia. Qed.

Lemma along_one {n} (M N : Term nat n) :
  transport selected M N -> along 1 M N.
Proof.
  intros T E q k P V; destruct (T _ _ _ P V) as [j [J B]].
  exists j; split; [exact J|change (8*j <= (8*k)*(8*k*1)); nia].
Qed.

Lemma along_compose {n} a b (M N R : Term nat n) :
  along a M N -> along b N R -> along (a+b) M R.
Proof.
  intros A B E q k P V.
  destruct (A _ _ _ P V) as [j [J Bound]], (B _ _ _ P J) as [h [H Bound']].
  exists h; split; auto.
  rewrite Nat.pow_add_r, Nat.pow_mul_r.
  eapply Nat.le_trans; [exact Bound'|now apply Nat.pow_le_mono_l].
Qed.

Theorem checked_equality {n} (p : EqualityCode n) :
  equality_check p = true ->
  along (rounds p) (equality_source p) (equality_target p) /\
  along (rounds p) (equality_target p) (equality_source p).
Proof.
  induction p as [M|s|p IH|p IH q JH]; cbn; intro H.
  - split; apply along_zero.
  - destruct (raw_step selected _ _ (step_code_sound s)); split; now apply along_one.
  - apply IH in H as []; auto.
  - apply andb_true_iff in H as [H Eq]; apply andb_true_iff in H as [P Q].
    apply term_eqb_correct in Eq; destruct (IH P) as [Pf Pr], (JH Q) as [Qf Qr].
    rewrite Eq in Pf,Pr; split; [eapply along_compose; eauto|].
    rewrite Nat.add_comm; eapply along_compose; eauto.
Qed.
End Selected.

Theorem constant_separation {n} (p : EqualityCode n) a b :
  equality_source p = 𝓤 a -> equality_target p = 𝓤 b ->
  equality_check p = true -> a = b.
Proof.
  intros A B H. destruct (checked_equality a p H) as [F _].
  rewrite A,B in F. destruct (F (fun _ _ _ => False) ground 1)
    as [j [[Eq _] _]]; [intros i q k []|repeat split|symmetry; exact Eq].
Qed.

Theorem sort_product_separation {n} (p : EqualityCode n) a D T :
  equality_source p = 𝓤 a -> equality_target p = Π D T ->
  equality_check p = true -> False.
Proof.
  intros A B H. destruct (checked_equality a p H) as [F _].
  rewrite A,B in F. destruct (F (fun _ _ _ => False) ground 1)
    as [j [[] _]]; [intros i q k []|repeat split].
Qed.

Print Assumptions written_edges.
Print Assumptions checked_equality.
Print Assumptions constant_separation.
Print Assumptions sort_product_separation.
