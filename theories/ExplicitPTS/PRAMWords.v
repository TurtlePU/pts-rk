From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMScopePorts PRAMScan PRAMProgram PRAMState
 RecordRequests PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMPieces.
Import ListNotations.

(** Even operand codes name physical intervals; odd ones name immediate
    rank tokens. A virtual product consists of its root and two such
    operands. The ranks are stored as unscaled rank numbers. *)
Definition encode (ptr:base->nat) x:=match x with known_rank r=>2*r+1|_=>2*ptr x end.
Definition odd e:=sub e (mul (lit 2) (half e)).
Definition bsize x:=choose (odd x) (lit 1) (load 98 (half x)).
Definition bword x j:=choose (odd x) (mul (lit 4) (half x)) (load 96 (add (half x) j)).
Definition bdepth x j:=choose (odd x) (lit 0) (sub (load 97 (add (half x) j)) (load 97 (half x))).
Definition fsize tag x y:=choose tag (add (lit 1) (add (bsize x) (bsize y))) (bsize x).
Definition fword tag x y j:=let k:=sub j (lit 1) in choose tag
 (choose j (choose (lt k (bsize x)) (bword x k) (bword y (sub k (bsize x)))) (lit 3)) (bword x j).
Lemma halves_digit k t:t<2->(2*k+t)/2=k.
Proof. intro T;replace (2*k+t) with (t+k*2) by lia;rewrite Nat.div_add,Nat.div_small by lia;lia. Qed.
Lemma odd_code s i e k t:t<2->value s i e=2*k+t->value s i (odd e)=t.
Proof. intros T E;cbn [odd sub mul lit value calculate];rewrite E,halves_digit by lia;lia. Qed.
Definition lifted_word w depth shift:=add w (mul (lit 4) (mul shift (mul (index_bit w) (le depth (payload w))))).
Lemma lifted_value s i w depth shift tok h k:value s i w=token_word tok->value s i depth=h->value s i shift=k->
 value s i (lifted_word w depth shift)=token_word (lifted k (tok,h)).
Proof.
 intros W H K;unfold lifted_word,index_bit;cbn [add mul eq sub lit value calculate];rewrite le_word;
 cbn [payload value];rewrite W,H,K;destruct tok as [r|j|a|o];cbn [token_word lifted].
 - pose proof (quotient_word r 0 ltac:(lia));rewrite Nat.add_0_r in H0;rewrite H0,Nat.sub_diag;cbn;lia.
 - rewrite (quotient_word j 1 ltac:(lia));replace (4*j+1-4*j) with 1 by lia;cbn;lia.
 - rewrite (quotient_word a 2 ltac:(lia));replace (4*a+2-4*a) with 2 by lia;cbn [Nat.eqb Nat.b2n];
   destruct (Nat.leb_spec h a),(Nat.ltb_spec a h);cbn;lia.
 - destruct o;cbn;lia.
Qed.
