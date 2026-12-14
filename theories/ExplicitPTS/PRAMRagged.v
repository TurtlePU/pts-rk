From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun PRAMColumns PRAMExpressions
 PRAMPacking GroupedRanges RangeMachine PRAMKernels PRAMMatrix.
Import ListNotations.

(** [start] reads an exclusive prefix from the previous inclusive cell.
    It is also used to subtract the common global prefix inside a row. *)
Definition start p arg:=choose arg (load p (sub arg (lit 1))) (lit 0).
Lemma start_value m i p x:value m i (start p x)=before (m p) (value m i x).
Proof. unfold start;rewrite choose_value;cbn [lit sub value calculate];destruct (value m i x);
 cbn [before Nat.eqb];auto;now rewrite Nat.sub_succ,Nat.sub_0_r. Qed.
Definition packing n cap:=
 [atrow n 218 (cell 217);summed n 218;atrow cap 219 (add index (lit 1));searched cap n 219 218 220;
  atrow cap 221 (sub index (start 218 (cell 220)))].
Lemma pack_store n cap s:
 let z:=semantics (packing n cap) s in let lengths:=s 217 in
 (forall i,i<n->z 218 i=prefix lengths (S i)) /\
 (forall i,i<cap->z 220 i=ticket n cap lengths i /\z 221 i=i-prefix lengths (ticket n cap lengths i)) /\
 forall p,p<218 \/221<p->forall i,z p i=s p i.
Proof.
 intros z lengths;set (ends:=padded n (fun i=>prefix (padded n lengths) (S i))).
 set (key:=padded cap (fun j=>j+1)).
 set (owners:=padded cap (fun i=>lower (S (scan_depth n)) ends (key i) 0 n)).
 assert (Ends:forall i,i<n->ends i=prefix lengths (S i)).
 { intros i I;unfold ends,padded;rewrite (proj2 (Nat.ltb_lt _ _) I);apply prefix_agrees;intros j J;now rewrite (proj2 (Nat.ltb_lt j n) ltac:(lia)). }
 assert (Own:forall i,i<cap->owners i=ticket n cap lengths i).
 { intros i I;unfold owners,padded,key,padded;rewrite (proj2 (Nat.ltb_lt _ _) I),Nat.add_1_r;unfold ticket;apply lower_agrees with (n:=n);auto;lia. }
 set (s0:=step (atrow n 218 (cell 217)) s);set (s1:=step (summed n 218) s0).
 set (s2:=step (atrow cap 219 (add index (lit 1))) s1);set (s3:=step (searched cap n 219 218 220) s2).
 assert (Word:forall i,s3 220 i=owners i /\s3 218 i=ends i) by (intro;split;reflexivity).
 assert (Last:z=step (atrow cap 221 (sub index (start 218 (cell 220)))) s3) by reflexivity.
 rewrite Last;split;[intros i I;rewrite at_other by lia;rewrite (proj2 (Word i));apply Ends,I|];split.
 - intros i I;rewrite at_other,at_self by lia;cbn [value sub calculate];rewrite start_value;
   change (s3 220 i=ticket n cap lengths i /\ i-before (s3 218) (s3 220 i)=i-prefix lengths (ticket n cap lengths i)).
   rewrite (proj1 (Word i)),Own by exact I;split;auto;f_equal;destruct (owner_spec n cap lengths i I) as [B _].
   destruct (ticket n cap lengths i);[reflexivity|cbn [before];rewrite (proj2 (Word _)),Ends by lia;reflexivity].
 - intros p P i;rewrite at_other by lia;unfold s3,s2,s1,s0;cbv beta iota zeta delta [step atrow update assign count port formula];
   destruct (Nat.eqb_spec 220 p),(Nat.eqb_spec 219 p),(Nat.eqb_spec 218 p);try lia;reflexivity.
Qed.
Theorem pack_at n cap s r k:r<n->k<s 217 r->prefix (s 217) n<=cap->
 let z:=semantics (packing n cap) s in let pos:=prefix (s 217) r+k in
 pos<cap /\z 220 pos=r /\z 221 pos=k.
Proof.
 intros R K Cap z p;assert (I:p<cap) by (pose proof (prefix_mono (s 217) (S r) n ltac:(lia));unfold p;cbn [prefix] in H;lia).
 destruct (pack_store n cap s) as [_ [O _]];fold z in O;destruct (O p I) as [A B].
 destruct (owner_spec n cap (s 217) p I) as [_ [At _]].
 assert (T:ticket n cap (s 217) p=r) by (apply (proj2 (At r R));unfold p;cbn [prefix];lia).
 rewrite T in *;unfold p in *;lia.
Qed.
Lemma packing_safe n cap:Forall (safe_kernel 280) (packing n cap).
Proof. unfold packing;repeat constructor;cbn [safe_kernel allowed safe count port formula cell lit add sub start choose];intuition lia. Qed.
Lemma packing_ticks n cap:duration (packing n cap)<=500*(scan_depth n+1).
Proof. unfold packing;cbv beta iota zeta delta [duration fold_right ticks weight formula atrow size cell lit add sub start choose];lia. Qed.
