From Stdlib Require Import List NArith Bool Lia PeanoNat.
Import ListNotations.

(** Formal positions and actual identities are different index spaces. *)
Definition bit (s:N) (i:nat) := N.testbit s (N.of_nat i).
Definition singleton i := N.setbit 0 (N.of_nat i).
Definition covered s t := forall i, bit s i=true -> bit t i=true.
Lemma member_union s t i : bit (N.lor s t) i = (bit s i || bit t i).
Proof. apply N.lor_spec. Qed.
Lemma member_single i j : bit (singleton i) j=Nat.eqb i j.
Proof.
  unfold bit,singleton. destruct (Nat.eq_dec i j) as [->|H].
  - rewrite N.setbit_eq, Nat.eqb_refl; reflexivity.
  - rewrite N.setbit_neq by lia. rewrite N.bits_0. symmetry; now apply Nat.eqb_neq.
Qed.
(** Canonical wire form of an MMB descriptor after removing its reserved
    bit. Even the largest legal descriptor fits in one XPR7 natural. *)
Definition packed (sort mask:N) (bound:bool) :=
  (256*mask+(if bound then 128 else 0)+sort)%N.
Theorem descriptor_width sort mask bound : (sort<128)%N -> (mask<2^55)%N ->
  (packed sort mask bound<2^63)%N.
Proof. intros S M. change (mask<36028797018963968)%N in M.
  change (packed sort mask bound<9223372036854775808)%N.
  unfold packed; destruct bound; lia. Qed.
Theorem descriptor_decodes sort mask bound : (sort<128)%N ->
  (packed sort mask bound /256)%N=mask /\
  (packed sort mask bound mod 256)%N=((if bound then 128 else 0)+sort)%N.
Proof. intro S; unfold packed.
  set (r:=((if bound then 128 else 0)+sort)%N).
  assert (R:(r<256)%N) by (unfold r; destruct bound; lia).
  split; symmetry; [apply N.div_unique with (r:=r)|apply N.mod_unique with (q:=mask)];
    unfold r in *; lia. Qed.
Print Assumptions descriptor_width.
Print Assumptions descriptor_decodes.
Inductive operand := atom (name:nat) | regular (allowed occurrences:N).
Record state := State { next:nat; images:list (nat*nat);
    actuals:list (N*N); seen:N }.
Definition empty := State 0 [] [] 0.
Definition permitted mask vars (p:nat*nat) :=
  bit mask (fst p) || negb (bit vars (snd p)).
Definition advance s x := match x with
  | atom a=>if bit (seen s) a then None else
      Some (State (S (next s)) ((next s,a)::images s) (actuals s) (N.lor (seen s) (singleton a)))
  | regular m v=>if forallb (permitted m v) (images s) then
      Some (State (next s) (images s) ((m,v)::actuals s) (N.lor (seen s) v)) else None end.
Fixpoint check s xs := match xs with []=>Some s | x::rest=>
  match advance s x with Some t=>check t rest | None=>None end end.
Definition valid s :=
  NoDup (map snd (images s)) /\
  (forall j a, In (j,a) (images s) -> j<next s /\ bit (seen s) a=true) /\
  (forall m v, In (m,v) (actuals s) -> covered v (seen s)) /\
  (forall j a m v, In (j,a) (images s) -> In (m,v) (actuals s) -> bit v a=true -> bit m j=true).
Lemma empty_valid : valid empty.
Proof. unfold valid,empty; cbn; intuition; constructor. Qed.
Lemma advance_valid s x t : valid s -> advance s x=Some t -> valid t.
Proof.
  destruct s as [n bs rs vs]; intros [D [B [C P]]]; cbn in *.
  destruct x as [a|m v]; cbn [advance seen next images actuals].
  - destruct (bit vs a) eqn:E; [discriminate|]. intros [= <-].
    unfold valid; cbn [images next actuals seen map snd]. split.
    + constructor; [|exact D]. intros InA. apply in_map_iff in InA as [[j b] [Q J]].
      cbn in Q; subst b. destruct (B _ _ J) as [_ S]; congruence.
    + split.
      * intros j b [Q|J]; [injection Q as <- <-|].
        -- split; [lia|rewrite member_union,member_single,Nat.eqb_refl; apply orb_true_r].
        -- destruct (B _ _ J) as [L S]; split; [lia|now rewrite member_union,S].
      * split.
        -- intros m v J i V. rewrite member_union,(C _ _ J _ V); reflexivity.
        -- intros j b m v [Q|J] A V; [injection Q as <- <-|eauto].
           rewrite (C _ _ A _ V) in E; discriminate.
  - destruct (forallb (permitted m v) bs) eqn:E; [|discriminate]. intros [= <-].
    unfold valid; cbn [images next actuals seen map snd]. split; [exact D|]. split.
    + intros j a J; destruct (B _ _ J) as [L S]. split; [exact L|now rewrite member_union,S].
    + split.
      * intros m' v' [Q|J] i V; rewrite member_union.
        -- injection Q as <- <-; now rewrite V, orb_true_r.
        -- now rewrite (C _ _ J _ V).
      * intros j a m' v' J [Q|A] V; [injection Q as <- <-|eauto].
        apply forallb_forall with (x:=(j,a)) in E; [|exact J].
        unfold permitted in E; cbn in E. now rewrite V,orb_false_r in E.
Qed.
Theorem checked_masks s xs t : valid s -> check s xs=Some t -> valid t.
Proof. revert s; induction xs; cbn; intros s V E; [now injection E as <-|].
  destruct (advance s a) eqn:A; [eapply IHxs; [eapply advance_valid|]; eassumption|discriminate]. Qed.
Theorem call_fresh xs t : check empty xs=Some t ->
  NoDup (map snd (images t)) /\
  forall j a m v, In (j,a) (images t) -> In (m,v) (actuals t) -> bit v a=true -> bit m j=true.
Proof. intros E. destruct (checked_masks _ _ _ empty_valid E) as [D [_ [_ P]]]; auto. Qed.
Print Assumptions call_fresh.

Definition members := fold_right (fun i s=>N.setbit s (N.of_nat i)) 0%N.
Definition accepts xs := match check empty xs with Some _=>true | None=>false end.
