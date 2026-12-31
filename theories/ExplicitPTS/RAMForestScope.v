From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RAMParents RAMScopeFields RAMAncestors RAMScopeLanes
 RAMForestProgram RAMForestLevels RAMForestQuery RAMForestDriver RAMForestDirectory
 CompactScope CompactRecords RecordCodec FrameDriver PRAMScan PRAMProgram PRAMState PRAMRows RadixMachine MachineRun BankLayout RankBlocks.
Import ListNotations.

(** A descending entry-spine edge subtracts one from the ordinal
    available at its child. The local depth, this previous-entry count,
    and the raw unsigned argument suffice for all scope tests. *)
Definition base n:=800+scan_depth n.
Definition glob n h:=Command n 46 (base n+h) 92
 (Publish Lane (minusE (ReadAt LeftBank (Const 0)) (plusE (Const 1) (ReadAt RightBank (plusE (Const n) Lane))))).
Definition limit_word xs g i:=match nth_error xs i with Some (Cell (Some t) _)=>match t with
 |rVar _|eVar _=>S (current_h xs i) |rGlobal _|eGlobal _|eUse _=>S (current_g g xs i)|_=>0 end|_=>1 end.
Definition has op xs:=fold_right (fun k rest=>Select (eqE op (Const k)) (Const 1) rest) (Const 0) xs.
Definition allow n:=let t:=ReadAt LeftBank Lane in Command n 1 93 94
 (Publish Lane (Select (has t [9;17]) (plusE (Const 1) (ReadAt RightBank Lane))
   (Select (has t [10;18;23]) (plusE (Const 1) (ReadAt RightBank (plusE (Const n) Lane))) (eqE t (Const 0))))).
Definition reject n:=let bound:=ReadAt LeftBank Lane in Command n 94 3 95
 (Publish Lane (Select bound (negE (ltE (ReadAt RightBank Lane) (minusE bound (Const 1)))) (Const 0))).
Definition scope n:=let h:=scan_depth n in
 link_cmd n previous_entry 40 56 91::concatenate n n 40 0 91 0 (base n)::RAMForestQuery.table n (base n) h++
 glob n h::concatenate n n 41 0 92 0 93::allow n::reject n::scan_commands n 95 h++[Command 1 95 95 58 (result_code n)].
Lemma glob_effect xs m:let n:=length xs in let h:=scan_depth n in m 46 0=RAMScopeLanes.count xs ->
 RadixMachine.agrees (n+n) (m (base n+h)) (RAMForestQuery.block n (parents xs) (edge_attr previous_entry xs) h)->
 let c:=glob n h in legal_stage (as_stage c m) /\RadixMachine.agrees n (transition c m 92) (current_g (RAMScopeLanes.count xs) xs).
Proof.
 intros n h C M c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;auto;intros i I.
 change (transition c m (destination c) i=current_g (RAMScopeLanes.count xs) xs i);rewrite (D i I).
 cbn [c glob lane_program incoming execute snd eval plusE minusE calculate left_port right_port banks];rewrite C,(M (n+i) ltac:(lia));
  unfold RAMForestQuery.block;rewrite packed_right;reflexivity.
Qed.
Lemma allow_effect xs g m:let n:=length xs in (forall i,m 1 i=tags xs i)->
 RadixMachine.agrees (n+n) (m 93) (packed n (current_h xs) (current_g g xs))->
 let c:=allow n in legal_stage (as_stage c m) /\RadixMachine.agrees n (transition c m 94) (limit_word xs g).
Proof.
 intros n T P c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;auto;intros i I.
 change (transition c m (destination c) i=limit_word xs g i);rewrite (D i I).
 cbn [c allow has fold_right lane_program incoming execute snd eval eqE plusE calculate left_port right_port banks];rewrite T,(P i ltac:(lia)),(P (n+i) ltac:(lia)),(packed_left n (current_h xs) (current_g g xs) i I),packed_right.
 unfold limit_word,tags;destruct (nth_error xs i) as [[[t|] stop]|];[destruct t| |];reflexivity.
Qed.
Lemma reject_effect xs g m:let n:=length xs in (forall i,m 3 i=args xs i)->
 RadixMachine.agrees n (m 94) (limit_word xs g)-> let c:=reject n in
 legal_stage (as_stage c m) /\RadixMachine.agrees n (transition c m 95) (indicator_zero (live xs g)).
Proof.
 intros n A V c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;auto;intros i I.
 change (transition c m (destination c) i=indicator_zero (live xs g) i);rewrite (D i I).
 cbn [c reject lane_program incoming execute snd eval negE eqE ltE minusE calculate left_port right_port banks];rewrite V,A by assumption.
 unfold limit_word,args,indicator_zero,live;destruct (nth_error xs i) as [[[t|] stop]|];[destruct t| |];cbn [argument local_check Nat.eqb Nat.b2n Nat.sub];
 repeat rewrite Nat.sub_0_r;repeat match goal with |-context[?p <? ?q]=>destruct (Nat.ltb_spec0 p q) end;try lia;reflexivity.
Qed.
Lemma join_two n f g a b dst m:RadixMachine.agrees n (m a) f->RadixMachine.agrees n (m b) g->
 let c:=concatenate n n a 0 b 0 dst in legal_stage (as_stage c m) /\RadixMachine.agrees (n+n) (transition c m dst) (packed n f g).
Proof.
 intros F G c;destruct (concatenate_effect n n a 0 b 0 dst m) as [L [Left [Right _]]];split;auto;intros i I.
 destruct (Nat.lt_ge_cases i n) as [J|J];[rewrite packed_left by assumption;transitivity (m a i);[apply Left|apply F];lia|].
 replace i with (n+(i-n)) by lia;rewrite packed_right;transitivity (m b (i-n));[apply Right|apply G];lia.
Qed.
Lemma final_scope xs m:let n:=length xs in let h:=scan_depth n in RadixMachine.agrees n (m 95) (indicator_zero (live xs (RAMScopeLanes.count xs))) ->
 let sc:=scan_commands n 95 h in let m1:=run sc m in let c:=Command 1 95 95 58 (result_code n) in
 Forall legal_stage (history sc m) /\legal_stage (as_stage c m1) /\transition c m1 58 0=Nat.b2n (RAMScopeLanes.flag xs).
Proof.
 intros n h A sc m1 c;destruct (scan_linked n 95 h m) as [V [L _]];fold sc m1 in V,L.
 destruct (command_lane c m1 ltac:(intros;reflexivity)) as [S F];split;[exact L|];split;[exact S|].
 change (transition c m1 (destination c) 0=Nat.b2n (RAMScopeLanes.flag xs));rewrite (F 0 Nat.lt_0_1).
 unfold RAMScopeLanes.flag;fold n h;destruct n as [|j];[reflexivity|].
 cbn [c result_code lane_program incoming execute snd eval eqE calculate left_port banks];rewrite (V j ltac:(lia));
 rewrite (scan_same (Datatypes.S j) _ _ h A j ltac:(lia));reflexivity.
Qed.
Lemma previous_table xs m:let n:=length xs in let h:=scan_depth n in
 at_bank xs m 3->at_bank xs m 4->
 let a:=link_cmd n previous_entry 40 56 91 in let b:=concatenate n n 40 0 91 0 (base n) in let t:=RAMForestQuery.table n (base n) h in
 let cs:=a::b::t in let z:=run cs m in Forall legal_stage (history cs m) /\
 RadixMachine.agrees (n+n) (z (base n+h)) (RAMForestQuery.block n (parents xs) (edge_attr previous_entry xs) h) /\
 effort cs<=(n+1)*(260+120*h) /\time cs<=260+60*h /\(forall p,p<91->forall i,z p i=m p i).
Proof.
 intros n h P K a b t cs z;set (m0:=transition a m);set (m1:=transition b m0).
 destruct (links xs previous_entry 40 56 91 m P K) as [L A];fold n a m0 in L,A.
 destruct (join_two n (parents xs) (edge_attr previous_entry xs) 40 91 (base n) m0) as [J V].
 { intros i I;unfold m0;rewrite untouched by discriminate;apply P;exact I. } { exact A. }
 fold b m1 in J,V;destruct (table_values n (base n) h m1 (parents xs) (edge_attr previous_entry xs) V (parent_lt_n xs)) as [S [M [W T]]];fold t in S,M,W,T.
 split;[constructor;[exact L|constructor;[exact J|exact S]]|];split;[exact (M h (Nat.le_refl h))|].
 assert (Cost:budget (lane_program a)<=200) by exact (link_budget xs previous_entry).
 split;[|split];try solve [unfold cs;cbn [effort time];change (width a) with n;cbn [b concatenate width lane_program read_word ltE plusE minusE budget expression_bound Nat.add Nat.max];nia].
 intros p B i;change (run t m1 p i=m p i);rewrite prefix_retained.
 - unfold m1,m0;rewrite !untouched by (cbn [a b concatenate link_cmd destination];unfold base;lia);reflexivity.
 - eapply Forall_impl;[|apply (weights_writes n (base n) h (fun d=>base n<=d<=base n+h));auto];cbn;unfold base;lia.
Qed.
Definition front n:=let h:=scan_depth n in link_cmd n previous_entry 40 56 91::concatenate n n 40 0 91 0 (base n)::RAMForestQuery.table n (base n) h.
Definition middle n:=let h:=scan_depth n in [glob n h;concatenate n n 41 0 92 0 93;allow n;reject n].
Definition back n:=scan_commands n 95 (scan_depth n)++[Command 1 95 95 58 (result_code n)].
Definition grade n:=600+160*scan_depth n.
Theorem scope_execute xs m:forest_view xs m->prefix_ok xs m 55->
 let n:=length xs in let cs:=scope n in let z:=run cs m in
 z 58 0=Nat.b2n (RAMScopeLanes.flag xs) /\Forall legal_stage (history cs m) /\effort cs<=(n+1)*grade n /\time cs<=grade n /\
 forall p,p<91->p<>58->forall i,z p i=m p i.
Proof.
 intros F Dir n cs z;destruct Dir as [Tag [End [Arg [Count Dir]]]];set (h:=scan_depth n).
 set (fr:=front n);set (m0:=run fr m);set (g:=glob n h);set (m1:=transition g m0);set (j:=concatenate n n 41 0 92 0 93);
 set (m2:=transition j m1);set (a:=allow n);set (m3:=transition a m2);set (k:=reject n);set (m4:=transition k m3).
 set (sc:=scan_commands n 95 h);set (m5:=run sc m4);set (final:=Command 1 95 95 58 (result_code n)).
 destruct (previous_table xs m (F 3 ltac:(lia)) (F 4 ltac:(lia))) as [L [M [W [T Keep]]]];fold n h in L,M,W,T,Keep.
 change (Forall legal_stage (history fr m)) in L;change (RadixMachine.agrees (n+n) (m0 (base n+h)) (RAMForestQuery.block n (parents xs) (edge_attr previous_entry xs) h)) in M;
 change (effort fr<=(n+1)*(260+120*h)) in W;change (time fr<=260+60*h) in T;change (forall p,p<91->forall i,m0 p i=m p i) in Keep.
 destruct (glob_effect xs m0 ltac:(rewrite Keep by lia;exact Count) M) as [G C];fold n h g m1 in G,C.
 destruct (join_two n (current_h xs) (current_g (RAMScopeLanes.count xs) xs) 41 92 93 m1) as [J B].
 { intros i I;unfold m1;rewrite untouched by discriminate;rewrite Keep by lia;exact (F 10 ltac:(lia) i I). } { exact C. }
 fold j m2 in J,B.
 destruct (allow_effect xs (RAMScopeLanes.count xs) m2 ltac:(intro i;unfold m2,m1;rewrite !untouched by discriminate;rewrite Keep by lia;apply Tag) B) as [A V];fold n a m3 in A,V.
 destruct (reject_effect xs _ m3 ltac:(intro i;unfold m3,m2,m1;rewrite !untouched by discriminate;rewrite Keep by lia;apply Arg) V) as [K R];fold n k m4 in K,R.
 destruct (final_scope xs m4 R) as [S [Last Exact]];fold n h sc m5 final in S,Last,Exact.
 assert (Seq:cs=fr++middle n++sc++[final]) by (unfold cs,scope,fr,front,middle;cbn [List.app];reflexivity).
 assert (Out:z=transition final m5) by (unfold z;rewrite Seq,!run_app;reflexivity).
 rewrite Out;split;[exact Exact|];split.
 - rewrite Seq,!history_app;fold m0;rewrite !Forall_app;split;[exact L|];split.
   + cbn [middle history];fold h g m1 j m2 a m3 k;constructor;[exact G|constructor;[exact J|constructor;[exact A|constructor;[exact K|constructor]]]].
   + split;[exact S|constructor;[exact Last|constructor]].
 - assert (MC:effort (middle n)<=200*(n+1) /\time (middle n)<=200).
   { cbn [middle glob concatenate allow has fold_right reject negE read_word effort time width lane_program plusE eqE ltE minusE budget expression_bound Nat.add Nat.max];split;nia. }
   assert (LC:budget (lane_program final)<=7) by (unfold final;destruct n;cbn [lane_program result_code budget expression_bound eqE];lia).
   pose proof (scan_charge n 95 h) as [SC ST];fold sc in SC,ST.
   assert (EF:effort [final]<=7) by (change (1*budget (lane_program final)+0<=7);lia).
   assert (TF:time [final]<=7) by (change (budget (lane_program final)+0<=7);lia).
   split.
   + rewrite Seq,!(proj1 (append_charge _ _));unfold grade;fold h;clear -W MC SC EF;nia.
   + split.
     * rewrite Seq,!(proj2 (append_charge _ _));unfold grade;fold h;clear -T MC ST TF;nia.
     * intros p P N i;unfold m5,sc,m4,m3,m2,m1;rewrite untouched by exact N;rewrite other_scans by lia;
   repeat rewrite untouched by (cbn [k a j g reject allow concatenate glob destination];lia);apply Keep;exact P.
Qed.
