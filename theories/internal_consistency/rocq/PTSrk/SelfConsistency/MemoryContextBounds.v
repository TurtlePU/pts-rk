(** Declaration completion has a single-exponential size bound. Nested
    binders multiply fixed syntax factors; expanded input size never becomes
    a tower height. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  MemoryContextCompletion.

Module MemoryContextBounds.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  MemoryContextCompletion.MemoryContextCompletion.

Lemma power_three n : 1<=n -> 3<=3^n.
Proof. intro H;change (3^1<=3^n);apply Nat.pow_le_mono_r;lia. Qed.

Lemma join E a b A B : 1<=a -> 1<=b ->
  A<=(E+1)*3^a -> B<=(Nat.max E A+1)*3^b ->
  1+A+B<=(E+1)*3^(1+a+b).
Proof.
  intros Ha Hb HA HB;pose proof (power_three _ Ha) as Pa;
    pose proof (power_three _ Hb) as Pb.
  assert (HM : Nat.max E A<=(E+1)*3^a) by (apply Nat.max_lub;nia).
  assert (HB' : B<=((E+1)*3^a+1)*3^b) by
    (eapply Nat.le_trans;[exact HB|apply Nat.mul_le_mono_r;lia]).
  rewrite !Nat.pow_add_r;cbn [Nat.pow];nia.
Qed.

Lemma extended_bound n (H : Fin n -> memory n) A E :
  (forall i,memory_nodes (H i)<=E) ->
  forall i,memory_nodes (extend H A i)<=Nat.max E (memory_nodes A).
Proof.
  intros HE i;dependent elimination i as [fzero|fsucc i];cbn [extend fin_match];
    unfold memory_shift;rewrite memory_rename_nodes;
      [apply Nat.le_max_r|eapply Nat.le_trans;[apply HE|apply Nat.le_max_l]].
Qed.

Theorem size n (t : memory n) : forall H E,
  (forall i,memory_nodes (H i)<=E) ->
  memory_nodes (complete t H)<=(E+1)*3^(memory_nodes t).
Proof.
  induction t;intros H E HE;cbn [complete memory_nodes].
  - cbn [Nat.pow];lia.
  - eapply join;[apply memory_nodes_positive|apply memory_nodes_positive|apply IHt1,HE|].
    apply IHt2,extended_bound,HE.
  - specialize (HE f);cbn [memory_nodes Nat.pow];lia.
  - eapply join;[apply memory_nodes_positive|apply memory_nodes_positive|apply IHt1,HE|].
    apply IHt2,extended_bound,HE.
  - eapply join;[apply memory_nodes_positive|apply memory_nodes_positive|apply IHt1,HE|].
    eapply Nat.le_trans;[apply IHt2,HE|].
    apply Nat.mul_le_mono_r;pose proof (Nat.le_max_l E (memory_nodes (complete t1 H)));lia.
  - eapply join;[apply memory_nodes_positive|apply memory_nodes_positive|apply IHt1,HE|].
    eapply Nat.le_trans;[apply IHt2,HE|].
    apply Nat.mul_le_mono_r;pose proof (Nat.le_max_l E (memory_nodes (complete t1 H)));lia.
Qed.

End MemoryContextBounds.
Print Assumptions MemoryContextBounds.join.
Print Assumptions MemoryContextBounds.extended_bound.
Print Assumptions MemoryContextBounds.size.
