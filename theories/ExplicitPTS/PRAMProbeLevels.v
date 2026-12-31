From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix.
Import ListNotations.

(** The logarithm and power columns for dynamic range lengths. The bound
    on the level number is a machine-size parameter, common to all lanes. *)
Definition level_step q h:=let pass:=lt (cell 235) (lit (2^h)) in
 [atrow q 236 (choose pass (cell 236) (lit h));atrow q 237 (choose pass (cell 237) (lit (2^h)))].
Fixpoint levels q h:=match h with 0=>[atrow q 236 (lit 0);atrow q 237 (lit 1)]
 |S k=>levels q k++level_step q (S k) end.
Lemma semantics_cat ks ts m:semantics (ks++ts) m=semantics ts (semantics ks m).
Proof. revert m;induction ks;intro m;[reflexivity|cbn [List.app semantics];apply IHks]. Qed.
Lemma levels_keep q h s p:p<>236->p<>237->forall i,semantics (levels q h) s p i=s p i.
Proof. intros A B i;induction h;[cbn [levels semantics];now rewrite !at_other by lia|].
 cbn [levels];rewrite semantics_cat;cbn [level_step semantics];now rewrite !at_other by lia. Qed.
Lemma levels_exact q h s i:i<q->let z:=semantics (levels q h) s in let len:=s 235 i in
 z 236 i=Nat.min h (Nat.log2 len) /\z 237 i=2^Nat.min h (Nat.log2 len).
Proof.
 intros I;induction h as [|h IH];intros z len.
 - unfold z;cbn [levels semantics];rewrite at_other, !at_self by lia;split;reflexivity.
 - cbv zeta in IH;set (prev:=semantics (levels q h) s);fold prev in IH;unfold z;cbn [levels];rewrite semantics_cat;fold prev.
   cbn [level_step semantics];rewrite at_other, !at_self by lia;rewrite !choose_value;cbn [lt cell lit value calculate];
   rewrite !at_other by lia;unfold prev at 1 || idtac.
   change (prev 235 i) with (semantics (levels q h) s 235 i);rewrite levels_keep by lia;fold len;fold prev;destruct IH as [A B].
   destruct (Nat.ltb_spec len (2^S h)) as [Low|High];cbn [Nat.eqb Nat.b2n].
   + assert (L:Nat.log2 len<=h) by (destruct len;[cbn;lia|apply Nat.log2_lt_pow2 in Low;lia]).
     fold len in A,B;rewrite A,B;rewrite (Nat.min_r h (Nat.log2 len) L),(Nat.min_r (S h) (Nat.log2 len) ltac:(lia));split;reflexivity.
   + assert (H:S h<=Nat.log2 len) by (apply Nat.log2_le_mono in High;rewrite Nat.log2_pow2 in High by lia;lia).
     rewrite Nat.min_l by lia;auto.
Qed.
Lemma duration_cat xs ys:duration (xs++ys)=duration xs+duration ys.
Proof. induction xs;[reflexivity|cbn [List.app];change (ticks a+duration (xs++ys)=ticks a+duration xs+duration ys);lia]. Qed.
Lemma levels_bounds q h: Forall (safe_kernel 340) (levels q h) /\Forall (fun k=>fan k<=q) (levels q h) /\
 duration (levels q h)<=1000*(h+1).
Proof.
 induction h;cbn [levels].
 - split;[repeat (apply Forall_cons || apply Forall_nil);cbv beta iota zeta delta [safe_kernel allowed safe count port formula atrow lit];intuition lia|].
   split;[repeat (apply Forall_cons || apply Forall_nil);cbv beta iota zeta delta [fan count atrow];lia|cbv [duration fold_right ticks atrow weight formula size lit];lia].
 - destruct IHh as [G [W T]];split;[apply Forall_app;split;auto;unfold level_step;repeat (apply Forall_cons || apply Forall_nil);cbv beta iota zeta delta [safe_kernel allowed safe count port formula atrow cell lit lt choose];intuition lia|].
   split;[apply Forall_app;split;auto;unfold level_step;repeat (apply Forall_cons || apply Forall_nil);cbv beta iota zeta delta [fan count atrow];lia|].
   rewrite duration_cat;unfold level_step;cbv beta iota zeta delta [duration fold_right ticks weight formula atrow size cell lit lt choose] in *;lia.
Qed.
