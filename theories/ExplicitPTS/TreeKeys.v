From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes FrameDriver PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns
  PRAMKernels PRAMMatrix RangeMachine GroupedRanges TreeCount TreeRelocation MachineRun.
Import ListNotations.

(** The upper-bound search for a relocated row reads keys calculated
    from the ends of the context subdivisions. An unused key lies past
    every record. The original framing bit and context length are kept
    separately while the scratch word bank is being constructed. *)
Definition heightF:=load 38 (lit 0).
Definition count_cell n:=match n with 0=>lit 0|S j=>load 10 (lit j) end.
Definition key_cell n:=let k:=sub heightF index in choose (lt index heightF)
   (sub (load 2 (add k (lit 1))) k) (lit (S n)).
Definition header n:=[atrow n 10 (eq (cell 1) (lit (opcode cExtend)));summed n 10;atrow 1 38 (count_cell n);
 atrow n 11 (key_cell n);atrow n 12 (add index (lit 1));searched n n 12 11 13].
Lemma nat_branch b x y:(if Nat.b2n b=?0 then y else x)=(if b then x else y :nat).
Proof. now destruct b. Qed.
Lemma passive k p: (match k with column op=>port op|summed _ u=>u|searched _ _ _ _ u=>u end)<>p->
 forall m i,step k m p i=m p i.
Proof. destruct k;cbn [step];intros N m i;unfold update,assign;now rewrite (proj2 (Nat.eqb_neq _ _) N). Qed.
Lemma summed_cell n p s i:i<n->step (summed n p) s p i=PRAMScan.prefix (s p) (S i).
Proof. intros I;cbn [step];unfold assign,padded;rewrite Nat.eqb_refl,(proj2 (Nat.ltb_lt _ _) I);reflexivity. Qed.
Lemma search_cell n p q d s i:i<n->step (searched n n p q d) s d i=lower (S (scan_depth n)) (s q) (s p i) 0 n.
Proof. intros I;cbn [step];unfold assign,padded;rewrite Nat.eqb_refl,(proj2 (Nat.ltb_lt _ _) I);reflexivity. Qed.
Lemma header_result xs s:(forall i,s 1 i=tags xs i)->(forall i,s 2 i=ends xs i)->
 let n:=length xs in let z:=semantics (header n) s in z 38 0=depth xs /\
 (forall j,j<n->z 11 j=TreeRelocation.key xs (depth xs) j) /\
 (forall i,i<n->z 13 i-1=TreeRelocation.locate xs (depth xs) i) /\
 (forall p,p<>10->p<>11->p<>12->p<>13->p<>38->forall i,z p i=s p i).
Proof.
 intros T E n z;unfold header in z.
 set (a:=step (atrow n 10 (eq (cell 1) (lit (opcode cExtend)))) s).
 set (b:=step (summed n 10) a);set (c:=step (atrow 1 38 (count_cell n)) b).
 set (d:=step (atrow n 11 (key_cell n)) c);set (v:=step (atrow n 12 (add index (lit 1))) d).
 assert (Z:z=step (searched n n 12 11 13) v) by reflexivity.
 assert (A:forall i,i<n->a 10 i=opens xs i).
 { intros i I;unfold a;rewrite at_self by auto;cbn [value cell eq lit calculate];unfold opens;now rewrite T. }
 assert (Count:c 38 0=depth xs).
 { unfold c;rewrite at_self by lia;unfold depth;fold n.
   destruct n as [|j];[reflexivity|];cbn [count_cell value lit];unfold b;rewrite summed_cell by lia;apply prefix_agrees,A. }
 assert (D:forall i,i<n->d 11 i=TreeRelocation.key xs (depth xs) i).
 { intros i I;unfold d;rewrite at_self by auto;unfold key_cell;rewrite choice;cbn [value sub lt add lit heightF calculate];
   rewrite Count,nat_branch;unfold TreeRelocation.key;fold n;rewrite Nat.add_1_r;unfold c,b,a;
   repeat rewrite passive by discriminate;now rewrite E. }
 assert (Keys:forall i,i<n->v 11 i=TreeRelocation.key xs (depth xs) i) by (intros;unfold v;rewrite at_other by lia;auto).
 rewrite Z;split;[unfold v,d;repeat rewrite passive by discriminate;auto|].
 split;[intros;rewrite passive by discriminate;auto|];split.
 - intros i I;rewrite search_cell by auto;assert (Q:v 12 i=S i) by (unfold v;rewrite at_self by auto;cbn [add lit value calculate];lia).
   rewrite Q;unfold TreeRelocation.locate;fold n;f_equal;apply lower_agrees with (n:=n);auto;lia.
 - intros p H1 H2 H3 H4 H5 i;unfold v,d,c,b,a;repeat rewrite passive by (cbn [atrow port];lia);reflexivity.
Qed.
