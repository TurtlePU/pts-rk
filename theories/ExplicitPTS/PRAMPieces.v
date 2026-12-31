From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals PRAMNames PRAMPattern PRAMRows PRAMScopePorts PRAMScan PRAMProgram PRAMState
 PRAMColumns PRAMExpressions PRAMKernels PRAMMatrix PRAMRagged.
Import ListNotations.

(** Row port 222 points to the beginning of each body.  Every occupied
    worker produces the substitution pattern word and the relative
    binder depth by reading the same physical token and depth banks. *)
Definition payload e:=half (half e).
Definition index_bit word:=eq (sub word (mul (lit 4) (payload word))) (lit 2).
Definition slot w d:=let k:=payload w in let keep:=add w (lit 1) in
 choose (index_bit w) (choose (eq k d) (lit 0) (choose (lt k d) keep (sub keep (lit 4)))) keep.
Definition pieces cap:=
 [atrow cap 225 (add (load 222 (cell 220)) (cell 221));
  atrow cap 226 (load 96 (cell 225));
  atrow cap 227 (sub (load 97 (cell 225)) (load 97 (load 222 (cell 220))));
  atrow cap 228 (slot (cell 226) (cell 227))].
Lemma slot_value m i w d tok base depth:value m i w=token_word tok ->value m i d=depth-base ->
 value m i (slot w d)=slot_word (local_piece base (tok,depth)).
Proof.
 intros W D;unfold slot,index_bit;rewrite !choose_value;cbn [lit sub add mul eq lt payload value calculate];rewrite W,D.
 destruct tok as [r|j|k|o];cbn [token_word slot_word local_piece fst snd].
 - pose proof (quotient_word r 0 ltac:(lia)) as K;rewrite Nat.add_0_r in K;rewrite K,Nat.sub_diag;cbn;lia.
 - rewrite (quotient_word j 1 ltac:(lia));replace (4*j+1-4*j) with 1 by lia;cbn;lia.
 - rewrite (quotient_word k 2 ltac:(lia));replace (4*k+2-4*k) with 2 by lia;cbn [Nat.eqb Nat.b2n].
   destruct (Nat.compare_spec k (depth-base)) as [E|L|R].
   + rewrite (proj2 (Nat.eqb_eq _ _) E);reflexivity.
   + rewrite (proj2 (Nat.eqb_neq k (depth-base)) ltac:(lia)),(proj2 (Nat.ltb_lt _ _) L);cbn;lia.
   + rewrite (proj2 (Nat.eqb_neq k (depth-base)) ltac:(lia)),(proj2 (Nat.ltb_ge k (depth-base)) ltac:(lia));cbn [slot_word token_word Nat.eqb Nat.b2n];
     destruct k;cbn;lia.
 - destruct o;reflexivity.
Qed.
Lemma semantic_app xs ys s:semantics (xs++ys) s=semantics ys (semantics xs s).
Proof. revert s;induction xs;intro s;[reflexivity|cbn [List.app semantics];apply IHxs]. Qed.
Lemma pieces_execute cap s i row off:
 i<cap->s 220 i=row->s 221 i=off->
 let a:=s 222 row in let d:=s 97 (a+off) in let base:=s 97 a in
 forall tok,s 96 (a+off)=token_word tok->
 let z:=semantics (pieces cap) s in z 227 i=d-base /\z 228 i=slot_word (local_piece base (tok,d)).
Proof.
 intros I Row Offset a d base tok Word z.
 set (p:=step (atrow cap 225 (add (load 222 (cell 220)) (cell 221))) s).
 set (w:=step (atrow cap 226 (load 96 (cell 225))) p).
 set (v:=step (atrow cap 227 (sub (load 97 (cell 225)) (load 97 (load 222 (cell 220))))) w).
 assert (Pos:p 225 i=a+off) by (unfold p;rewrite at_self by exact I;cbn [add cell value calculate];now rewrite Row,Offset).
 assert (Token:w 226 i=token_word tok).
 { unfold w;rewrite at_self by exact I;cbn [value cell];rewrite Pos;unfold p;rewrite at_other by lia;exact Word. }
 assert (Depth:v 227 i=d-base).
 { unfold v;rewrite at_self by exact I;cbn [value sub cell calculate];unfold w;rewrite !at_other by lia;
   rewrite Pos;unfold p;rewrite !at_other by lia;now rewrite Row. }
 split;[unfold z;change (step (atrow cap 228 (slot (cell 226) (cell 227))) v 227 i=d-base);now rewrite at_other by lia|].
 change (step (atrow cap 228 (slot (cell 226) (cell 227))) v 228 i=slot_word (local_piece base (tok,d))).
 rewrite at_self by exact I;apply slot_value;[change (v 226 i=token_word tok);unfold v;rewrite at_other by lia;exact Token|exact Depth].
Qed.
Lemma pieces_safe cap:Forall (safe_kernel 280) (pieces cap).
Proof. unfold pieces;repeat constructor;cbn [safe_kernel allowed safe count port formula slot index_bit payload cell lit add eq sub lt mul choose];intuition lia. Qed.
Lemma pieces_ticks cap:duration (pieces cap)<=2000.
Proof. unfold pieces;cbv beta iota zeta delta [duration fold_right ticks weight formula atrow size slot index_bit payload cell lit add sub mul eq lt choose];lia. Qed.
