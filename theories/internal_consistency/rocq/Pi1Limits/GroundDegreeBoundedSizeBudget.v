From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRProofs.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeObservationSize GroundDegreeTableSize
 GroundDegreeBoundedRealizer GroundDegreeBoundedSizeLeaves.
Import ListNotations Codes.
Unset Implicit Arguments.

Definition index_cap n := (n+3)*(n+3).
Lemma indices_fit n : S n<=index_cap n.
Proof. unfold index_cap;nia. Qed.
Definition case_cap n := nodes Bottom+(n+2)*(8+stock+nodes Bottom+numerals(index_cap n)).
Lemma flat_raw {k} (xs:list(Term nat k)) b (fits:forall t,In t xs->nodes t<=b) :
 nodes(FlatOr xs)<=nodes Bottom+length xs*(2+nodes Bottom+b).
Proof.
 unfold FlatOr;induction xs as [|a xs ih];cbn [length fold_right].
 - rewrite lift_size;lia.
 - specialize(ih ltac:(intros;apply fits;right;assumption));pose proof(fits a (or_introl eq_refl)).
   fold (@FlatOr k xs).
   fold (@FlatOr k xs) in ih.
   assert(cost: forall u v:Term nat k,nodes(Arrow u v)=S(nodes u+nodes v)) by
     (intros;unfold Arrow;cbn [nodes];now rewrite shift_size).
   rewrite cost;unfold Neg;rewrite cost,lift_size;lia.
Qed.
Lemma raw_cases n : nodes(CaseAt n (@V0 0))<=case_cap n.
Proof.
 unfold CaseAt,case_cap. eapply Nat.le_trans;[apply(flat_raw _ (6+stock+numerals(index_cap n)))|].
 - intros t h;apply in_app_iff in h as [inside|[<-|[]]].
   + apply in_map_iff in inside as [j [<- idx]]. apply in_seq in idx.
     pose proof(numeral_bound j (index_cap n) ltac:(pose proof(indices_fit n);lia)).
     assert(e:nodes Equality<=stock) by library_entry Equality.
     unfold EqAt;cbn [nodes V0];rewrite !lift_size;lia.
   + pose proof(numeral_bound (S n) _ (indices_fit n)).
     assert(e:nodes Order<=stock) by library_entry Order.
     unfold LeAt;cbn [nodes V0];rewrite !lift_size;lia.
 - rewrite length_app,length_map,length_seq;cbn [length];nia.
Qed.
Definition motive_cap n := 30+2*stock+case_cap n.
Lemma raw_motive n : nodes(lam Domain (InvariantAt n V0))<=motive_cap n.
Proof.
 pose proof(raw_cases n).
 assert(d:nodes Domain<=stock) by library_entry Domain.
 assert(g:nodes G<=stock) by library_entry G.
 unfold motive_cap,InvariantAt,GAt,Arrow;cbn [nodes];repeat first [rewrite shift_size | rewrite lift_size | progress cbn [nodes V0]];lia.
Qed.
Definition challenge_cap n :=
 (stock+2+2*numerals(index_cap n)+31*(1+law_budget(2+n))+nodes top_proof+4)*nodes Bottom.
Lemma raw_no_back n : nodes(no_back n)<=challenge_cap n.
Proof.
 unfold no_back,challenge_cap. eapply Nat.le_trans;[apply challenge_size|].
 apply Nat.mul_le_mono_r. unfold LeAt;cbn [nodes];rewrite lift_size.
 pose proof(numeral_bound (S n) _ (indices_fit n)).
 pose proof(numeral_bound n (index_cap n) ltac:(pose proof(indices_fit n);lia)).
 assert(h:nodes Order<=stock) by library_entry Order. lia.
Qed.

Definition base n := let N:=index_cap n in
 2+stock+numerals N+observed N+sums N+products N+motive_cap n+challenge_cap n.
Definition height n k := (n+40)^k*base n.
Definition paid n k t := weight t<=height n k.
Lemma first n : 1<=base n.
Proof. unfold base;lia. Qed.
Lemma zero_height n : height n 0=base n.
Proof. unfold height;cbn [Nat.pow];lia. Qed.
Lemma layer n k : height n (S k)=(n+40)*height n k.
Proof. unfold height;cbn [Nat.pow];nia. Qed.
Lemma room n i j : i<=j -> height n i<=height n j.
Proof. intro h;unfold height;apply Nat.mul_le_mono_r,Nat.pow_le_mono_r;lia. Qed.
Lemma floor n k : base n<=height n k.
Proof. rewrite <-(zero_height n) at 1;apply room;lia. Qed.
Lemma raise_paid n i j t : paid n i t -> i<=j -> paid n j t.
Proof. intros h lev;eapply Nat.le_trans;[exact h|apply room,lev]. Qed.
Lemma atom_paid n k t : nodes t<=base n -> paid n k (closed t).
Proof. intro h;eapply Nat.le_trans;[exact h|apply floor]. Qed.
Lemma name_paid n k i : paid n k (name i).
Proof. eapply Nat.le_trans;[apply(first n)|apply floor]. Qed.
Lemma binary_fee n k x y : x<=height n k -> y<=height n k -> S(x+y)<=height n (S k).
Proof. rewrite layer;pose proof(first n);pose proof(floor n k);nia. Qed.
Lemma call_paid n k f x : paid n k f->paid n k x->paid n (S k)(call f x).
Proof. apply binary_fee. Qed.
Lemma arrow_paid n k f x : paid n k f->paid n k x->paid n (S k)(arrow f x).
Proof. apply binary_fee. Qed.
Lemma lambda_paid n k i f x : paid n k f->paid n k x->paid n (S k)(lambda i f x).
Proof. apply binary_fee. Qed.
