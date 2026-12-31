From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun.
Import ListNotations.

(** Relocate a subprogram's private banks without changing the instructions
    issued by its lanes. The caller can keep unrelated live arrays. *)
Definition rename (f:nat->nat) c:=Command (width c) (f (left_port c)) (f (right_port c)) (f (destination c)) (lane_program c).
Definition matches f (small large:store):=forall p i,large (f p) i=small p i.
Lemma equal_inputs f c a b :matches f a b ->same (incoming b (rename f c)) (incoming a c).
Proof. intros M [] i;apply M. Qed.
Lemma barrier_same n a b p i :same a b->barrier n a p i=barrier n b p i.
Proof. intro M;unfold barrier;assert (E:forall j,execute a j initialized p=execute b j initialized p) by (intro j;apply execute_same,M).
  assert (K:forall js,find (fun j=>fst (execute a j initialized p)=?i) js=find (fun j=>fst (execute b j initialized p)=?i) js).
  { induction js;cbn [find];auto;now rewrite E,IHjs. }
  rewrite K;destruct (find _ _);now rewrite ?E.
Qed.
Lemma after_rename f : (forall p q,f p=f q->p=q)->forall c a b,matches f a b ->
  matches f (transition c a) (transition (rename f c) b).
Proof.
  intros Inj c a b M p i;unfold transition;cbn [rename destination width lane_program];destruct (Nat.eqb_spec p (destination c)) as [->|N];
  [rewrite Nat.eqb_refl;apply barrier_same,equal_inputs,M|
   rewrite (proj2 (Nat.eqb_neq _ _) ltac:(intro H;apply N,Inj,H));apply M].
Qed.
Theorem relocated f : (forall p q,f p=f q->p=q)->forall cs a b,matches f a b ->
  matches f (run cs a) (run (map (rename f) cs) b) /\
  (Forall legal_stage (history cs a)->Forall legal_stage (history (map (rename f) cs) b)).
Proof.
  intros Inj;induction cs as [|c cs IH];intros a b M;cbn [map run history];[tauto|].
  pose proof (after_rename _ Inj c _ _ M) as T;destruct (IH _ _ T) as [V L];split;auto;intro A;inversion A as [|? ? [X Y] J];subst;constructor;[|auto].
  assert (E:forall i,write_at (as_stage (rename f c) b) i=write_at (as_stage c a) i) by
    (intro;unfold write_at;apply execute_same,equal_inputs,M).
  split;intros;rewrite !E in *;try apply Y;auto.
  change (fst (write_at (as_stage c a) i)<width c /\ transition (rename f c) b (f (destination c)) (fst (write_at (as_stage c a) i))=snd (write_at (as_stage c a) i)).
  rewrite T;apply X;assumption.
Qed.
Lemma rename_cost f cs : effort (map (rename f) cs)=effort cs /\time (map (rename f) cs)=time cs.
Proof. induction cs;cbn [map effort time rename width lane_program] in *;lia. Qed.
