From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMScopePorts PRAMScan PRAMProgram PRAMState
 PRAMOperands RecordRequests PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMPieces PRAMWords.
Import ListNotations.

(** Primitive word-address agreement for any real or immediate base. *)
Definition holds_base s i e t:=value s i (bsize e)=ClosedTarget.size t /\
 forall j k,value s i j=k->k<ClosedTarget.size t->
 value s i (bword e j)=token_word (nth k (Intervals.prefix t) (rank_token 0)) /\
 value s i (bdepth e j)=snd (nth k (annotate 0 t) (rank_token 0,0)).
Lemma immediate s i e r:value s i e=2*r+1->holds_base s i e (rank r).
Proof.
 intros E;assert (K:value s i (odd e)=1) by (apply odd_code with (k:=r);auto).
 assert (H:value s i (half e)=r) by (cbn [value];rewrite E;apply halves_digit;lia).
 split;[unfold bsize;rewrite choose_value,K;reflexivity|];intros j k J B;change (k<1) in B;replace k with 0 by lia;
 unfold bword,bdepth;rewrite !choose_value,K;cbn [Nat.eqb mul lit value calculate];change (value s i e/2) with (value s i (half e));rewrite H;split;reflexivity.
Qed.
Lemma region s i e t a: value s i e=2*a->s 98 a=ClosedTarget.size t->
 (forall k,k<ClosedTarget.size t->
  s 96 (a+k)=token_word (nth k (Intervals.prefix t) (rank_token 0)) /\
  s 97 (a+k)-s 97 a=snd (nth k (annotate 0 t) (rank_token 0,0)))->holds_base s i e t.
Proof.
 intros E Size Cells;assert (Z:value s i e=2*a+0) by lia.
 assert (K:value s i (odd e)=0) by (apply odd_code with (k:=a);auto).
 assert (H:value s i (half e)=a) by (cbn [value];rewrite Z;apply halves_digit;lia).
 split;[unfold bsize;rewrite choose_value,K;cbn [Nat.eqb value];change (value s i e/2) with (value s i (half e));now rewrite H|].
 intros j k J B;unfold bword,bdepth;rewrite !choose_value,K;cbn [Nat.eqb lit sub add value calculate];rewrite J;
 change (value s i e/2) with (value s i (half e));rewrite H;now apply Cells.
Qed.
Definition form_tree tag (x y:tree):=if tag=?0 then x else ClosedTarget.node prod_tag x y.
Lemma formula_slot s i tag e f x y:holds_base s i e x->holds_base s i f y->
 let t:=form_tree (value s i tag) x y in value s i (fsize tag e f)=ClosedTarget.size t /\
 forall j k,value s i j=k->k<ClosedTarget.size t->value s i (fword tag e f j)=token_word (nth k (Intervals.prefix t) (rank_token 0)).
Proof.
 intros [X WX] [Y WY] t;unfold fsize,fword;rewrite choose_value;unfold t,form_tree;
 destruct (value s i tag=?0) eqn:Product;[split;auto;intros j k J K;rewrite choose_value,Product;apply WX;auto|].
 cbn [add lit value calculate];rewrite X,Y;split;[cbn [ClosedTarget.size];lia|].
 intros j [|k] J K;rewrite !choose_value,Product,J;[reflexivity|].
 cbn [Nat.eqb lt sub lit value calculate];rewrite J,X,Nat.sub_succ,Nat.sub_0_r;cbn [Intervals.prefix nth];
 destruct (Nat.ltb_spec k (ClosedTarget.size x)) as [Left|Right];cbn [Nat.b2n Nat.eqb].
 - rewrite app_nth1 by (rewrite prefix_length;lia);apply WX;auto;cbn [sub lit value calculate];rewrite J;lia.
 - rewrite app_nth2 by (rewrite prefix_length;lia);rewrite prefix_length;apply WY;
   [cbn [sub lit value calculate];rewrite X,J;lia|cbn [ClosedTarget.size] in K;lia].
Qed.
