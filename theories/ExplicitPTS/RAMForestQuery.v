From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RAMParents RAMAncestors RAMScopeFields RAMScopeLanes RAMBinding RAMDeclarations
 PRAMScan PRAMProgram PRAMState PRAMRows RadixMachine MachineRun BankLayout RankBlocks FrameDriver RecordCodec.
Import ListNotations.

(** Each level packs its ancestor and accumulated edge weight into two
    adjacent ranges. Doubling reads the old bank only. All levels remain
    addressable for the subsequent descending binder queries. *)
Definition block n P W r:=packed n (jump P r) (total P W r).
Definition offset n x:=plusE (Const n) x.
Definition row_index n:=Select (ltE Lane (Const n)) Lane (minusE Lane (Const n)).
Definition extend_code n:=Assign MidReg (row_index n)
  (Assign PivotReg (ReadAt LeftBank (Var MidReg))
   (Publish Lane (Select (ltE Lane (Const n)) (ReadAt LeftBank (Var PivotReg))
     (plusE (ReadAt LeftBank (offset n (Var MidReg))) (ReadAt LeftBank (offset n (Var PivotReg))))))).
Definition extend_cmd n base r:=Command (n+n) (base+r) (base+r) (base+S r) (extend_code n).
Fixpoint table n base r:=match r with 0=>[]|S k=>table n base k++[extend_cmd n base k] end.
Lemma row_at n j m r:eval m j r (row_index n)=if j<?n then j else j-n.
Proof. unfold row_index;cbn [ltE minusE eval calculate];destruct (j<?n);reflexivity. Qed.
Lemma extend n base r P W m:RadixMachine.agrees (n+n) (m (base+r)) (block n P W r) ->
 (forall i,i<n->P i<n) ->let c:=extend_cmd n base r in legal_stage (as_stage c m) /\
 RadixMachine.agrees (n+n) (transition c m (base+S r)) (block n P W (S r)).
Proof.
 intros M B c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;auto;intros j J.
 change (transition c m (destination c) j=block n P W (S r) j);rewrite (D j J).
 cbn [c extend_cmd extend_code lane_program incoming execute snd];rewrite row_at.
 cbn [c extend_cmd incoming left_port banks eval ltE offset plusE calculate setreg];
 destruct (Nat.ltb_spec0 j n) as [K|K];cbn [Nat.eqb Nat.b2n].
 - rewrite (M j ltac:(lia));unfold block;rewrite packed_left by lia.
   pose proof (jump_bound P n B r j K) as U;rewrite (M (jump P r j) ltac:(lia));unfold block;rewrite !packed_left by assumption;reflexivity.
 - set (i:=j-n);assert (I:i<n) by (unfold i;lia).
   rewrite (M i ltac:(lia));unfold block;rewrite packed_left by exact I.
   pose proof (jump_bound P n B r i I) as G;rewrite (M (n+i) ltac:(lia)),(M (n+jump P r i) ltac:(lia)).
   replace j with (n+i) at 1 by (unfold i;lia);unfold block;rewrite !packed_right;reflexivity.
Qed.
Lemma table_values n b r m P W:RadixMachine.agrees (n+n) (m b) (block n P W 0)->(forall i,i<n->P i<n)->
 let cs:=table n b r in Forall legal_stage (history cs m) /\
 (forall j,j<=r->RadixMachine.agrees (n+n) (run cs m (b+j)) (block n P W j)) /\
 effort cs<=60*(n+n)*r /\time cs<=60*r.
Proof.
 intros A B;induction r as [|r [L [M [W0 T0]]]];intro cs.
 - split;[constructor|];split;[intros j J;replace j with 0 by lia;now rewrite Nat.add_0_r|cbn;lia].
 - set (old:=run (table n b r) m);set (c:=extend_cmd n b r).
   destruct (extend n b r P W old (M r ltac:(lia)) B) as [J V];fold c in J,V.
   unfold cs;cbn [table];rewrite run_app,history_app;fold old c;split;[apply Forall_app;split;[exact L|constructor;[exact J|constructor]]|].
   split;[intros j H;destruct (Nat.eq_dec j (S r)) as [->|K];[exact V|cbn [run];intros i I;rewrite untouched by (change (b+j<>b+S r);lia);apply M;lia]|].
   pose proof (append_charge (table n b r) [c]) as X;cbn [effort time c extend_cmd extend_code row_index offset width lane_program budget expression_bound plusE minusE ltE Nat.max Nat.add] in X;nia.
Qed.
Definition qcode n:=Assign MidReg (row_index n) (Assign KeyReg (ReadAt LeftBank (Var MidReg))
 (Assign LowReg (ReadAt LeftBank (offset n (Var MidReg)))
 (Assign PivotReg (ReadAt RightBank (offset n (Var KeyReg))) (Publish Lane
  (Select (ltE Lane (Const n))
    (Select (ltE (Var LowReg) (Var PivotReg)) (Var KeyReg) (ReadAt RightBank (Var KeyReg)))
    (Select (ltE (Var LowReg) (Var PivotReg)) (Var LowReg) (minusE (Var LowReg) (Var PivotReg)))))))).
Definition qcmd n b r p:=Command (n+n) p (b+r) p (qcode n).
Fixpoint descend n b r p:=match r with 0=>[]|S t=>qcmd n b t p::descend n b t p end.
Lemma query_step n b r p P W N K m:RadixMachine.agrees (n+n) (m p) (packed n N K)->
 RadixMachine.agrees (n+n) (m (b+r)) (block n P W r)->(forall i,i<n->N i<n)->
 let c:=qcmd n b r p in legal_stage (as_stage c m) /\
 RadixMachine.agrees (n+n) (transition c m p) (packed n (next_bank P W r N K) (left_bank P W r N K)).
Proof.
 intros A M B c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;auto;intros j J.
 change (transition c m (destination c) j=packed n (next_bank P W r N K) (left_bank P W r N K) j);rewrite (D j J).
 cbn [c qcmd qcode lane_program incoming execute snd];rewrite row_at.
 cbn [c qcmd incoming left_port right_port banks eval ltE offset minusE plusE calculate setreg].
 destruct (Nat.ltb_spec0 j n) as [I|I];cbn [Nat.eqb Nat.b2n].
 - rewrite (A j ltac:(lia)),(A (n+j) ltac:(lia));rewrite (packed_left n N K j I),packed_right.
   rewrite (M (n+N j) ltac:(pose proof (B j I);lia)),(M (N j) ltac:(pose proof (B j I);lia)).
   unfold block;rewrite packed_right,!packed_left by auto;unfold next_bank,skip_block;
    destruct (Nat.ltb_spec0 (K j) (total P W r (N j))),(Nat.leb_spec0 (total P W r (N j)) (K j));try lia;reflexivity.
 - set (i:=j-n);assert (V:i<n) by (unfold i;lia);rewrite (A i ltac:(lia)),(A (n+i) ltac:(lia));rewrite (packed_left n N K i V),packed_right.
   rewrite (M (n+N i) ltac:(pose proof (B i V);lia)).
   replace j with (n+i) at 1 by (unfold i;lia);unfold block;rewrite !packed_right;unfold left_bank,skip_block;
   destruct (Nat.ltb_spec0 (K i) (total P W r (N i))),(Nat.leb_spec0 (total P W r (N i)) (K i));try lia;reflexivity.
Qed.
Lemma descend_result n b P W r:forall p N K m, b+r<p ->
 (forall i,i<n->P i<n) ->(forall i,i<n->N i<n)->
 (forall j,j<r->RadixMachine.agrees (n+n) (m (b+j)) (block n P W j))->
 RadixMachine.agrees (n+n) (m p) (packed n N K)->
 let cs:=descend n b r p in Forall legal_stage (history cs m) /\
 RadixMachine.agrees n (run cs m p) (query_answer P W r N K) /\effort cs<=60*(n+n)*r /\time cs<=60*r.
Proof.
 induction r;intros p N K m G C B T A cs.
 - split;[constructor|];split;[intros i I;cbn [cs descend run query_answer];rewrite A by lia;now apply packed_left|cbn;lia].
 - set (c:=qcmd n b r p);set (old:=transition c m);set (u:=next_bank P W r N K);set (l:=left_bank P W r N K).
   destruct (query_step n b r p P W N K m A (T r ltac:(lia)) B) as [L V];fold c old u l in L,V.
   destruct (IHr p u l old ltac:(lia) C (next_bound P W n r N K C B)) as [S [E [F H]]].
   { intros j J i I;unfold old;rewrite untouched by (change (b+j<>p);lia);apply T;assumption || lia. }
   { exact V. }
   split;[constructor;assumption|];split;[exact E|];unfold cs;cbn [descend effort time qcmd qcode width lane_program budget expression_bound row_index offset ltE plusE minusE Nat.max Nat.add];nia.
Qed.
Definition payload_count op:=fold_right (fun k z=>Select (eqE op (Const k)) (Const 1) z) (Const 0) [9;10;17;18;23].
Definition init_cmd n p:=let i:=minusE Lane (Const n) in Command (n+n) 1 3 p
 (Publish Lane (Select (ltE Lane (Const n)) Lane (Select (payload_count (ReadAt LeftBank i)) (ReadAt RightBank i) (Const 0)))).
Lemma init_effect xs p m:(forall i,m 1 i=tags xs i)->(forall i,m 3 i=args xs i)->
 let n:=length xs in let c:=init_cmd n p in legal_stage (as_stage c m) /\RadixMachine.agrees (n+n) (transition c m p) (packed n (fun i=>i) (payloads xs)).
Proof.
 intros O A n c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;auto;intros j J.
 change (transition c m (destination c) j=packed n (fun i=>i) (payloads xs) j);rewrite (D j J).
 cbn [c init_cmd lane_program incoming execute snd eval ltE minusE payload_count fold_right eqE calculate left_port right_port banks];rewrite O,A.
 destruct (Nat.ltb_spec0 j n);cbn [Nat.eqb Nat.b2n];[symmetry;now apply packed_left|].
 unfold packed;rewrite (proj2 (Nat.ltb_ge j n) ltac:(lia)).
 unfold tags,args,payloads;destruct (nth_error xs (j-n)) as [[[t|] stop]|];[destruct t| |];reflexivity.
Qed.
Definition final_cmd n p dst:=Command n p 40 dst (Publish Lane (ReadAt RightBank (ReadAt LeftBank Lane))).
Lemma query_bound P W r n:(forall i,i<n->P i<n)->forall N K,(forall i,i<n->N i<n)->
 forall i,i<n->query_answer P W r N K i<n.
Proof. intros B;induction r;intros;cbn [query_answer];[auto|];apply IHr;[apply next_bound;assumption|assumption]. Qed.
Lemma lookup_effect xs p dst m :let n:=length xs in let r:=scan_depth n in let P:=parents xs in let W:=edge_attr binding xs in
 RadixMachine.agrees n (m p) (query_answer P W r (fun i=>i) (payloads xs))->RadixMachine.agrees n (m 40) P->
 let c:=final_cmd n p dst in legal_stage (as_stage c m) /\RadixMachine.agrees n (transition c m dst) (fun i=>binder xs i (payloads xs i)).
Proof.
 intros n r P W A B c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;auto;intros j J.
 change (transition c m (destination c) j=binder xs j (payloads xs j));rewrite (D j J).
 change (m 40 (m p j)=binder xs j (payloads xs j));rewrite (A j J),B.
 - unfold binder;rewrite query_realizes;reflexivity.
 - apply query_bound;auto;intros u H;pose proof (parent_in_range xs u);unfold P;lia.
Qed.
