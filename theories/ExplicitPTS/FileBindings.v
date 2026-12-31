From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors
  RAMDeclarations RAMScopeLanes Paths ClosedTarget CompactViews CompactMachine CompactScope CompactRecords MarkedCursor ParallelJudgments RecordRequests RecordDecision.
Import ListNotations.

Definition local_pointer xs p:=erased_at (S (binder xs p (payloads xs p))).
Definition file_indices xs count:=Indices (local_pointer xs) (statement_address xs 0 count).
Definition bank_agrees a (env:list nat) (L:CompactMachine.bank):=
  forall i k,nth_error env i=Some k -> erased a (S k)=L (length env-S i).
Lemma first_binding a env L p t : bank_agrees a env L -> erased a (S p)=t ->
  bank_agrees a (p::env) (store L (length env) t).
Proof.
  intros A T [|i] k K;cbn [nth_error length] in *;unfold store.
  - injection K as <-;replace (S (length env)-1) with (length env) by lia;now rewrite Nat.eqb_refl.
  - assert (B:i<length env) by (apply nth_error_Some;congruence).
    replace (length env-S i =? length env) with false by (symmetry;apply Nat.eqb_neq;lia).
    change (erased a (S k) = if length env-S i =? length env then t else L (length env-S i)).
    rewrite (proj2 (Nat.eqb_neq (length env-S i) (length env)) ltac:(lia));auto.
Qed.
Lemma no_bindings a : bank_agrees a [] blank_bank.
Proof. intros [|i] k H;discriminate. Qed.
Lemma slot_child xs p x i env : framed_region xs -> shape x -> placed xs p x ->slots xs p env->
  i<length (children_of x) ->
  slots xs (child xs p i) (if increment RAMAncestors.binding (top x) i=?0 then env else p::env).
Proof. intros F S X V I;rewrite (physical_child _ _ _ _ X I);now apply child_slots. Qed.

Theorem proof_environment xs a D g : framed_region xs -> reads_proofs xs a ->
  (forall p,local_type D p=local_pointer xs p) ->
  forall c p env L,placed xs p (proof_node c) -> scoped_code g (length env) c=true ->
  slots xs p env -> bank_agrees a env L ->
  environment xs a D p (length env) L c.
Proof.
  intros F E LP;induction c;intros p env L X V Slots Match.
  all:
    assert (Depth:levels RAMAncestors.binding xs p=length env) by (symmetry;eapply slot_depth;exact Slots);
    assert (Field:forall i y,nth_error (children_of (proof_node ltac:(match type of X with placed _ _ (proof_node ?c)=>exact c end))) i=Some y ->placed xs (child xs p i) y)
      by (intros;eapply (located_child _ _ _ _ _ X);assumption);
    pose proof (slot_child xs p _ 0 env F (proj2 (proof_form _)) X Slots) as S0;
    pose proof (slot_child xs p _ 1 env F (proj2 (proof_form _)) X Slots) as S1;
    pose proof (slot_child xs p _ 2 env F (proj2 (proof_form _)) X Slots) as S2;
    pose proof (slot_child xs p _ 3 env F (proj2 (proof_form _)) X Slots) as S3.
  all: cbn [environment];split;[exact Depth|].
  all: split;[try solve [intros k K;discriminate]|];
    cbn [scoped_code] in V;repeat rewrite andb_true_iff in V;try exact I.
  { intros k C K;injection C as ->;rewrite LP;unfold local_pointer;cbn [fetch];unfold payloads;rewrite (located_head _ _ _ X);
    cbn [proof_node top payload].
    destruct (nth_error env k) as [b|] eqn:N;[|apply nth_error_None in N;lia].
    assert (I:p<length xs) by (pose proof (located_size _ _ _ X);pose proof (nonempty_size (proof_node (occurrence (index k))));lia).
    rewrite (proj1 (lookup_slot xs p env k b Slots N I));auto. }
  all: repeat match goal with H: ?n < length (children_of _) -> _ |- _ =>
         first [specialize (H ltac:(cbn [proof_node children_of length];lia))|clear H] end.
  all: try match goal with X:placed _ _ (proof_node (product_code ?u ?v)) |- _ => idtac end.
  all: cbn [proof_node top increment Nat.eqb Nat.b2n Nat.ltb] in S0,S1,S2,S3 || idtac.
  all: repeat match goal with Q:slots _ _ (if _ then _ else _) |- _ => cbn [top proof_node increment Nat.eqb Nat.b2n Nat.ltb] in Q end.
  all: try match goal with H:scoped_code _ _ ?y=true /\ _, J:forall _ _, _, M:bank_agrees _ _ _ |- _=>idtac end.
  all: try split;try first [
    eapply IHc1;[apply Field;reflexivity|tauto|eassumption|assumption]
   |eapply IHc2;[apply Field;reflexivity|tauto|eassumption|assumption]
   |eapply IHc;[apply Field;reflexivity|tauto|eassumption|assumption]
   |change (environment xs a D _ (length (p::env)) _ _);eapply IHc2;
      [apply Field;reflexivity|cbn [length];tauto|eassumption|apply first_binding;[exact Match|]];
      apply (E (child xs p 0) c1 (Field 0 (proof_node c1) eq_refl));exists g,(length env);tauto].
  all: apply (IHc2 _ (p::env) (store L (length env) (erase c1)));
    [apply Field;reflexivity|cbn [length];tauto|assumption|apply first_binding;[exact Match|]].
  all: apply (E (child xs p 0) c1 (Field 0 (proof_node c1) eq_refl));exists g,(length env);tauto.
Qed.
