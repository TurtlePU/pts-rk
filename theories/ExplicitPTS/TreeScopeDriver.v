From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMLayout RAMFrameLanes RAMScopeFields RecordCodec FrameDriver RecordRequests
 TreeEncoding TreeFramed TreeScopeInput TreeScopeBanks PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMMatrix MachineRun.
Import ListNotations.

Definition local_index op:=add (eq op (lit (opcode (rVar 0)))) (eq op (lit (opcode (eVar 0)))).
Definition forbidden op:=add (eq op (lit (opcode (eGlobal 0)))) (add (eq op (lit (opcode (rGlobal 0)))) (eq op (lit (opcode (eUse 0))))).
Definition check:=let op:=cell 1 in let d:=choose (lt index (load 2 (lit 2))) (lit 0) (load 38 (lit 0)) in
 choose (local_index op) (lt (cell 3) (add d (cell 41))) (mul (eq (eq op (lit 0)) (lit 0)) (eq (forbidden op) (lit 0))).
Definition inputs xs h (s:store):=(forall i,s 1 i=tags xs i) /\(forall i,s 2 i=ends xs i) /\(forall i,s 3 i=args xs i) /\
 s 38 0=h /\(forall i,i<length xs->s 41 i=current_h xs i).
Lemma check_value xs h s:inputs xs h s->forall i,i<length xs->value s i check=Nat.b2n (checked xs h i).
Proof.
 intros [T [E [A [H D]]]] i I;unfold check;rewrite choice;cbn [lt add value calculate];rewrite choice;
 cbn [forbidden local_index cell lt add eq mul lit value calculate];rewrite !T,E,A,H,D by auto;
 unfold checked,TreeScopeBanks.local,cutoff,tags,args,tag_at;
 destruct (i<?ends xs 2),(nth_error xs i) as [[[t|] last]|];try destruct t;
 cbn [opcode Nat.eqb Nat.b2n Framing.code local_check Nat.add Nat.mul argument];try reflexivity;
 repeat match goal with |-context[?i<?0]=>rewrite (proj2 (Nat.ltb_ge i 0) ltac:(lia)) end;reflexivity.
Qed.
Definition prep n:=PRAMColumns.code 320 (Put n 34 check).
Definition program n:=prep n++conjunction n 34 32 33.
Definition per_lane:=weight (Put 1 34 check).
Theorem scope_run xs h s:inputs xs h s->let n:=length xs in let cs:=program n in
 (run cs s 33 0=1 <->TreeScopeBanks.flag xs h=true) /\Forall legal_stage (history cs s) /\
 work (history cs s)<=(n+1)*(per_lane+32*(scan_depth n+1)) /\span (history cs s)<=per_lane+32*(scan_depth n+1).
Proof.
 intros M n cs;set (op:=Put n 34 check);set (u:=run (prep n) s).
 assert (Allowed:allowed 320 op) by (unfold op;repeat constructor).
 destruct (update_correct 320 op s s Allowed (fun _ _ _=>eq_refl)) as [L A];fold (prep n) u in A,L.
 assert (V:forall i,i<n->u 34 i=Nat.b2n (checked xs h i)).
 { intros i I;rewrite (A 34 ltac:(lia));change ((if i<?n then value s i check else 0)=Nat.b2n (checked xs h i));rewrite (proj2 (Nat.ltb_lt i n) I);apply check_value;auto. }
 destruct (conjunction_run n 34 32 33 u) as [J [W [S [B _]]]];unfold cs,program;rewrite run_app,history_app;fold u.
 split;[rewrite B;unfold TreeScopeBanks.flag;rewrite forallb_forall;split;intros C i I|split;[apply Forall_app;split;assumption|]].
 - apply in_seq in I;specialize (C i ltac:(lia));rewrite V in C by lia;destruct (checked xs h i);cbn in C;congruence.
 - rewrite V by exact I;assert (JIn:In i (seq 0 n)) by (apply in_seq;lia);specialize (C i JIn);rewrite C;discriminate.
 - rewrite work_app,span_app;pose proof (operation_cost 320 op) as [C P];change (effort (prep n)<=n*per_lane) in C;change (time (prep n)<=per_lane) in P;
   pose proof (charged (prep n) s);split;nia.
Qed.
