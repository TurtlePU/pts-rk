(** Physical slice rows for arbitrary numerical truth-incidence tables. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Uniform Require Import FiniteTable.
From Uniform Require Validation.
From AppendixA Require FiniteCodes.
From ModelData Require Table Auxiliary.
Import ListNotations.

Definition test c b i j := (b mod divisor c (address i j)) =? 0.
Lemma test_spec c b i j : test c b i j = true <-> Validation.entry c b i j.
Proof. unfold test,Validation.entry; rewrite Nat.eqb_eq; apply Nat.Lcm0.mod_divide. Qed.

Definition push d E e x := (x + S d * e) mod (S E).
Lemma push_bound d E e x : push d E e x <= E.
Proof. unfold push; pose proof (Nat.mod_upper_bound (x+S d*e) (S E) ltac:(lia)); lia. Qed.
Lemma update_spec d E e x z (env:e<=E) (obj:x<=d) (next:z<=E) :
  (exists q, q<=d /\ x+S d*e=z+S E*q) <-> z=push d E e x.
Proof.
  unfold push. split.
  - intros [q [_ eqn]]. rewrite eqn, (Nat.mul_comm (S E)), Nat.Div0.mod_add, Nat.mod_small; lia.
  - intros ->. exists ((x+S d*e)/(S E)). split.
    + assert ((x+S d*e)/(S E) < S d) by (apply Nat.Div0.div_lt_upper_bound; nia). lia.
    + pose proof (Nat.div_mod (x+S d*e)(S E) ltac:(lia)); lia.
Qed.

Definition output k E c b r e a :=
  FiniteCodes.mask (fun x => Table.memberb x a && test c b r (push (Table.top k) E e x))
    (Table.size k).
Lemma bit k E c b r e a x (obj:x<=Table.top k) :
  FiniteCodes.member x (output k E c b r e a) <->
  FiniteCodes.member x a /\ Validation.entry c b r (push (Table.top k) E e x).
Proof. unfold output. rewrite FiniteCodes.mask_spec,andb_true_iff,test_spec.
  apply Table.top_spec in obj. unfold Table.memberb,FiniteCodes.member; tauto. Qed.
Lemma output_bound k E c b r e a : output k E c b r e a <= a.
Proof.
  apply FiniteCodes.subset_le. intros x hit. apply FiniteCodes.mask_spec in hit as [_ bit].
  now apply andb_true_iff in bit as [yes _].
Qed.

Definition addr r e a := address (address r e) a.
Definition limit D E R := address (addr R E D) D.
Definition period D E R := factorial (limit D E R).
Definition indices top := seq 0 (S top).
Definition triples D E R := list_prod (indices R) (list_prod (indices E) (indices D)).
Definition key (f:nat->nat->nat->nat) (p : nat * (nat*nat)) :=
  let '(r,(e,a)):=p in address (addr r e a) (f r e a).
Definition payload D E R f := pack (period D E R) (map (key f) (triples D E R)).
Lemma listed D E R r e a : In (r,(e,a)) (triples D E R) <-> r <= R /\ e <= E /\ a <= D.
Proof. unfold triples,indices. rewrite !in_prod_iff,!in_seq; lia. Qed.
Lemma key_bound D E R r e a y (range:r<=R /\ e<=E /\ a<=D) (Y:y<=D) :
  address (addr r e a) y <= limit D E R.
Proof. destruct range as [o [p q]]. unfold limit,addr.
  repeat apply Auxiliary.address_mono; assumption. Qed.

Theorem read D E R f r e a y (range:r<=R /\ e<=E /\ a<=D) (Y:y<=D)
    (bound:forall i j h, i<=R -> j<=E -> h<=D -> f i j h<=D) :
  Validation.entry (period D E R) (payload D E R f) (addr r e a) y <-> y=f r e a.
Proof.
  unfold Validation.entry,payload. rewrite (read_pack _ (limit D E R)).
  - rewrite in_map_iff. split.
    + intros [[n [m h]] [eqn _]]; cbn [key] in eqn.
      apply address_inj in eqn as [ix out]; apply address_inj in ix as [ix ->].
      apply address_inj in ix as [-> ->]. symmetry; exact out.
    + intros ->. exists (r,(e,a)); split; [reflexivity|now apply listed].
  - apply factorial_positive.
  - now apply key_bound.
  - intros; apply factorial_multiple; assumption.
  - apply Forall_forall; intros p P. apply in_map_iff in P as [[n [m h]] [<- inside]].
    apply listed in inside as [N [M H]]. apply key_bound; auto.
Qed.

Definition slice_period k E R := period (Table.top k) E R.
Definition slices k E R c b := payload (Table.top k) E R (output k E c b).
Lemma slice_row k E R c b r e a y (small:r<=R /\ e<=E /\ a<=Table.top k) (Y:y<=Table.top k) :
  Validation.entry (slice_period k E R) (slices k E R c b) (addr r e a) y <->
  y=output k E c b r e a.
Proof. apply read; auto. intros. eapply Nat.le_trans; [apply output_bound|assumption]. Qed.

(** One factor per input triple; the price is independent of the bit values. *)
Definition storage D E R := divisor (period D E R) (limit D E R) ^ (S R * (S E * S D)).
Lemma payload_bound k E R c b : slices k E R c b <= storage (Table.top k) E R.
Proof.
  unfold slices,payload,storage. pose (D:=Table.top k); fold D.
  assert (fits:Forall (fun n=>n<=limit D E R) (map (key (output k E c b)) (triples D E R))).
  { apply Forall_forall; intros p inside; apply in_map_iff in inside as [[r [e a]] [<- inside]].
    apply listed in inside. apply key_bound; [exact inside|].
    pose proof (output_bound k E c b r e a); lia. }
  eapply Nat.le_trans; [apply Table.pack_limit, fits|].
  unfold triples,indices. rewrite length_map,!length_prod,!length_seq. reflexivity.
Qed.
Print Assumptions bit.
Print Assumptions slice_row.
Print Assumptions payload_bound.
