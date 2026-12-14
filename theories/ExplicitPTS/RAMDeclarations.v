From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMBinding
  RAMScopeFields RAMScopeLanes PRAMScan PRAMProgram PRAMRows CompactScope CompactMachine CompactRecords.
Import ListNotations.

(** An address stack lists innermost binder records first. The inductive
    specification follows actual parent edges. Lookup is the parallel
    bit-skip algorithm, with one final read of the binder's parent link. *)
Inductive slots xs : nat -> list nat -> Prop :=
| no_slots : slots xs 0 []
| inherit_slots i env : 0<i<length xs -> slots xs (parents xs i) env ->
    edge_attr binding xs i=0 -> slots xs i env
| new_slot i env : 0<i<length xs -> slots xs (parents xs i) env ->
    edge_attr binding xs i=1 -> slots xs i (parents xs i::env).

Definition binder xs i k:=parents xs (select_edge (parents xs) (edge_attr binding xs) (scan_depth (length xs)) i k).
Lemma slot_depth xs i env : slots xs i env -> length env=levels binding xs i.
Proof. induction 1;[now rewrite level_zero| |]; rewrite (level_edge xs binding i H),H1;cbn [length];lia. Qed.
Lemma slot_witness xs i env : slots xs i env -> forall k p, nth_error env k=Some p ->
  exists d, d<i /\ meets (parents xs) (edge_attr binding xs) i k d /\
  parents xs (steps (parents xs) d i)=p /\ levels binding xs p=length env-S k.
Proof.
  induction 1 as [|i env I prev IH W|i env I prev IH W]; intros k p E.
  - destruct k;discriminate.
  - destruct (IH _ _ E) as [d [D [[V J] [P L]]]];exists (S d).
    pose proof (parent_lt xs i ltac:(lia));unfold meets;cbn [steps cost];rewrite W;intuition lia.
  - destruct k as [|k];cbn [nth_error] in E.
    + inversion E;subst;exists 0;cbn [steps cost length];unfold meets;cbn [steps cost].
      pose proof (slot_depth _ _ _ prev);intuition lia.
    + destruct (IH _ _ E) as [d [D [[V J] [P L]]]];exists (S d).
      pose proof (parent_lt xs i ltac:(lia));unfold meets;cbn [steps cost length];rewrite W;intuition lia.
Qed.
Theorem lookup_slot xs i env k p : slots xs i env -> nth_error env k=Some p -> i<length xs ->
  binder xs i k=p /\ levels binding xs p=length env-S k.
Proof.
  intros S E I;destruct (slot_witness _ _ _ S _ _ E) as [d [D [M [P L]]]].
  unfold binder; rewrite (select_exact _ _ _ _ _ d) by (pose proof (covers (length xs));lia || exact M);auto.
Qed.
Lemma child_slots xs p x i env : framed_region xs -> shape x -> placed xs p x ->slots xs p env->
  i<length (children_of x) ->
  let j:=position p x i in
  slots xs j (if increment binding (top x) i =? 0 then env else p::env).
Proof.
  intros F A X S I;cbn zeta;destruct (canonical_children _ _ _ F A X i I) as [P [H _]].
  pose proof (children_placed _ _ _ X) as C.
  assert (J: 0<position p x i<length xs).
  { pose proof (located_size _ _ _ X) as Z;destruct x;cbn [children_of situated length] in I,C;[lia|..].
    all: repeat match type of C with _ /\ _=>destruct C as [? C] end;
      repeat match goal with Y:placed _ _ ?y |- _=>pose proof (nonempty_size y);apply located_size in Y end;
      repeat (destruct i as [|i];[idtac|cbn in I;try lia]);unfold position;cbn [children_of starts nth nodes] in *;lia. }
  destruct (Nat.eqb_spec (increment binding (top x) i) 0).
  - eapply inherit_slots; [exact J|now rewrite P|lia].
  - assert (B:increment binding (top x) i<=1) by (destruct (top x);cbn [increment];try lia;
      match goal with |- context[Nat.b2n ?b]=>destruct b end;cbn;lia).
    pose proof (new_slot xs _ env J ltac:(now rewrite P) ltac:(lia)) as K; now rewrite P in K.
Qed.

(** The file header spine begins at base and contains the entries in
    reverse declaration order. After the preceding file come the proof
    and its statement, so both addresses require only exclusive-end reads. *)
Definition entry_address base count ordinal:=base+(count-S ordinal).
Definition proof_address xs base count ordinal:=ends xs (S (entry_address base count ordinal)).
Definition statement_address xs base count ordinal:=ends xs (proof_address xs base count ordinal).
Fixpoint statement_value f i := match f with empty_lib=>None | next_entry p c T=>
  if i =? entries p then Some T else statement_value p i end.
Lemma encoded_declaration xs f : forall base i, placed xs base (library_node f) -> i<entries f ->
  exists prev c T, i=entries prev /\ statement_value f i=Some T /\
    placed xs (entry_address base (entries f) i) (library_node (next_entry prev c T)) /\
    placed xs (proof_address xs base (entries f) i) (proof_node c) /\
    placed xs (statement_address xs base (entries f) i) (raw_node T).
Proof.
  induction f as [|f IH c T];intros b i X I;cbn [entries] in I;[lia|].
  pose proof (children_placed _ _ _ X) as C;cbn [library_node children_of situated] in C;destruct C as [F [A [B _]]].
  cbn [entries statement_value];destruct (Nat.eqb_spec i (entries f)) as [->|K].
  - exists f,c,T;split;[reflexivity|];split;[reflexivity|]. unfold statement_address,proof_address,entry_address.
    rewrite Nat.sub_diag,Nat.add_0_r;repeat split;auto.
    all: rewrite (located_end _ _ _ F);try assumption;rewrite (located_end _ _ _ A);assumption.
  - destruct (IH (S b) i F ltac:(lia)) as [p [u [U [N [V [Y [L Q]]]]]]].
    exists p,u,U;unfold statement_address,proof_address,entry_address in *;
    replace (b+(S (entries f)-S i)) with (S b + (entries f-S i)) by lia;repeat split;assumption.
Qed.
Lemma verified_entry_count f : CompactMachine.count (out (verify f))=entries f.
Proof. induction f;cbn [verify out sequence pure count entries];congruence. Qed.
Lemma statement_bank f i T : statement_value f i=Some T -> statements (out (verify f)) i=T.
Proof.
  induction f as [|f IH c A];[discriminate|];cbn [statement_value verify sequence pure out statements].
  unfold store;rewrite verified_entry_count;destruct (i =? entries f);[now injection 1|apply IH].
Qed.
Theorem global_statement xs f base i : placed xs base (library_node f) -> i<entries f ->
  placed xs (statement_address xs base (entries f) i) (raw_node (statements (out (verify f)) i)).
Proof.
  intros X I;destruct (encoded_declaration _ _ _ _ X I) as [p [c [T [_ [A [_ [_ B]]]]]]].
  rewrite (statement_bank _ _ _ A);exact B.
Qed.
