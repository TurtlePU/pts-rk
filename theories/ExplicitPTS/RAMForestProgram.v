From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RAMParents RAMScopeFields RAMAncestors RAMBinding RAMDeclarations
 RAMEraseRegion RankLayout PhysicalHeads RAMScopeLanes RAMForestParent RAMForestLevels RAMForestQuery
 FrameDriver RecordCodec PRAMScan PRAMProgram PRAMState PRAMRows RadixMachine MachineRun BankLayout RankBlocks.
Import ListNotations.

(** Public physical columns are 40 (parent), 41 (local depth), 42
    (erasure owner), 43 (product-rank owner), 44 (first non-cast), and
    45 (local variable's declaration).  The two binding columns use
    saved packed doubling tables; ordinals 0..2 are decoded inputs. *)
Definition tower (n:nat):=100.
Definition temp n:=102+scan_depth n.
Definition stages n k:=let h:=scan_depth n in match k with
 |3=>RAMForestParent.program n 100 2 (temp n) 40
 |4=>[combine n 1 2 56]
 |5=>[link_cmd n binding 40 56 57]
 |6=>link_cmd n component 40 56 42::powers n 42 h
 |7=>rank_link n 40 1 43::powers n 43 h
 |8=>cast_link n 1 59::powers (S n) 59 h++[column n 59 44 0 1]
 |9=>concatenate n n 40 0 57 0 (tower n)::RAMForestQuery.table n (tower n) h
 |10=>[column n (tower n+h) 41 n 1]
 |11=>RAMForestQuery.init_cmd n (temp n)::descend n (tower n) h (temp n)++[final_cmd n (temp n) 45]
 |_=>[] end.
Definition forest n:=flat_map (stages n) (seq 3 9).
Definition at_bank xs m k:=let n:=length xs in let h:=scan_depth n in match k with
 |0=>forall i,m 1 i=tags xs i|1=>forall i,m 2 i=ends xs i|2=>forall i,m 3 i=args xs i
 |3=>RadixMachine.agrees n (m 40) (parents xs)
 |4=>forall i,m 56 i=packed n (tags xs) (ends xs) i
 |5=>RadixMachine.agrees n (m 57) (edge_attr binding xs)
 |6=>RadixMachine.agrees n (m 42) (RAMEraseRegion.owner xs)
 |7=>RadixMachine.agrees n (m 43) (RankLayout.owner xs)
 |8=>RadixMachine.agrees n (m 44) (first_token xs)
 |9=>forall j,j<=h->RadixMachine.agrees (n+n) (m (tower n+j)) (RAMForestQuery.block n (parents xs) (edge_attr binding xs) j)
 |10=>RadixMachine.agrees n (m 41) (current_h xs)
 |11=>RadixMachine.agrees n (m 45) (fun i=>binder xs i (payloads xs i))
 |_=>True end.
Definition prepared xs m k:=forall t,t<k->at_bank xs m t.
Definition price n:=400*(scan_depth n+2).
Definition paid n cs m:=Forall legal_stage (history cs m) /\effort cs<=(n+1)*price n /\time cs<=price n.
Lemma one_paid n c m:legal_stage (as_stage c m)->width c<=n+1 ->budget (lane_program c)<=400->paid n [c] m.
Proof. intros L B W;split;[constructor;[exact L|constructor]|];cbn [effort time];unfold price;split;nia. Qed.
Lemma parent_lt_n xs:forall i,i<length xs->parents xs i<length xs.
Proof. intros i I;pose proof (parent_in_range xs i);lia. Qed.
Lemma owner_group n m Q (p:nat) c :
 width c=n ->destination c=p -> budget (lane_program c)<=200 ->legal_stage (as_stage c m) ->
 RadixMachine.agrees n (transition c m p) Q->(forall i,i<n->Q i<n)->
 let h:=scan_depth n in let cs:=c::powers n p h in
 paid n cs m /\RadixMachine.agrees n (run cs m p) (jump Q h).
Proof.
 intros D Z B L A G h cs;set (m0:=transition c m).
 destruct (powers_effect n Q p h m0 A G) as [_ [J [V [W T]]]];split;[|exact V].
 split;[constructor;assumption|];unfold cs;cbn [effort time];rewrite D;unfold price;fold h;split;nia.
Qed.
Lemma on_copy n p dst f m:RadixMachine.agrees n (m p) f->let c:=column n p dst 0 1 in
 legal_stage (as_stage c m) /\RadixMachine.agrees n (transition c m dst) f.
Proof.
 intros A c;destruct (BankLayout.column_effect n p dst 0 1 m) as [L [M _]];split;[exact L|];intros i I.
 transitivity (m p (0+i*1));[exact (M i I)|cbn;rewrite Nat.mul_1_r;apply A;exact I].
Qed.
Lemma cast_phase xs m:(forall i,m 1 i=tags xs i)->
 let n:=length xs in let cs:=stages n 8 in paid n cs m /\RadixMachine.agrees n (run cs m 44) (first_token xs).
Proof.
 intros T n cs;set (a:=cast_link n 1 59);set (m0:=transition a m);set (h:=scan_depth n);set (q:=powers (S n) 59 h);
 set (m1:=run q m0);set (b:=column n 59 44 0 1).
 destruct (cast_linked xs 1 59 m T) as [L A];fold n a m0 in L,A.
 destruct (powers_effect (S n) (skip_cast xs) 59 h m0 A (cast_closed xs)) as [_ [J [V [W U]]]];fold q m1 in J,V,W,U.
 destruct (on_copy n 59 44 (first_token xs) m1 ltac:(intros i I;apply V;lia)) as [K R];fold b in K,R.
 assert (C:cs=a::q++[b]) by reflexivity.
 split;[|rewrite C;cbn [run];rewrite run_app;exact R];split.
 - rewrite C;cbn [history];fold m0;constructor;[exact L|];rewrite history_app;fold m1;apply Forall_app;split;[exact J|constructor;[exact K|constructor]].
 - rewrite C;cbn [effort time];pose proof (append_charge q [b]);unfold price;fold h;
   cbn [effort time a b cast_link column width lane_program budget expression_bound plusE eqE read_word Nat.add] in *;nia.
Qed.
Lemma block_init xs m:at_bank xs m 3->at_bank xs m 5->let n:=length xs in let c:=concatenate n n 40 0 57 0 (tower n) in
 legal_stage (as_stage c m) /\RadixMachine.agrees (n+n) (transition c m (tower n)) (RAMForestQuery.block n (parents xs) (edge_attr binding xs) 0).
Proof.
 intros P W n c;destruct (concatenate_effect n n 40 0 57 0 (tower n) m) as [L [A [B _]]];split;[exact L|].
 intros i I;unfold RAMForestQuery.block;destruct (Nat.lt_ge_cases i n) as [J|J].
 - rewrite packed_left by assumption;transitivity (m 40 i);[apply A;assumption|apply P;exact J].
 - replace i with (n+(i-n)) by lia;rewrite packed_right;transitivity (m 57 (i-n));[apply B;lia|apply W;lia].
Qed.
Lemma tower_phase xs m :at_bank xs m 3->at_bank xs m 5->let n:=length xs in let cs:=stages n 9 in paid n cs m /\at_bank xs (run cs m) 9.
Proof.
 intros P W n cs;set (a:=concatenate n n 40 0 57 0 (tower n));set (m0:=transition a m);set (h:=scan_depth n);
 set (q:=RAMForestQuery.table n (tower n) h);destruct (block_init xs m P W) as [L I];fold n a m0 in L,I.
 destruct (table_values n (tower n) h m0 (parents xs) (edge_attr binding xs) I (parent_lt_n xs)) as [J [M [V T]]];fold q in J,M,V,T.
 split;[|exact M];split;[constructor;assumption|];change (effort (a::q)<=(n+1)*price n /\time (a::q)<=price n);unfold price;fold h;
 cbn [effort time a concatenate width lane_program read_word ltE plusE minusE budget expression_bound Nat.add Nat.max];nia.
Qed.
Lemma depth_phase xs m:at_bank xs m 9->let n:=length xs in let cs:=stages n 10 in paid n cs m /\at_bank xs (run cs m) 10.
Proof.
 intros M n cs;set (h:=scan_depth n);set (c:=column n (tower n+h) 41 n 1);
 destruct (BankLayout.column_effect n (tower n+h) 41 n 1 m) as [L [V _]];fold c in L,V.
 split;[apply one_paid;[exact L|change (n<=n+1);lia|cbn [c column lane_program read_word plusE budget expression_bound Nat.add];lia]|].
 intros i I;transitivity (m (tower n+h) (n+i*1));[exact (V i I)|];rewrite Nat.mul_1_r;
 transitivity (RAMForestQuery.block n (parents xs) (edge_attr binding xs) h (n+i));
 [exact (M h (Nat.le_refl h) (n+i) ltac:(change (n+i<n+n);change (i<n) in I;lia))|unfold RAMForestQuery.block;rewrite packed_right;reflexivity].
Qed.
Lemma descend_writes n b r p:Forall (fun c=>destination c=p) (descend n b r p).
Proof. induction r;constructor;auto. Qed.
Lemma lookup_phase xs m:at_bank xs m 0->at_bank xs m 2->at_bank xs m 3->at_bank xs m 9->
 let n:=length xs in let cs:=stages n 11 in paid n cs m /\at_bank xs (run cs m) 11.
Proof.
 intros O A P T n cs;set (h:=scan_depth n);set (p:=temp n);set (b:=tower n);set (a:=RAMForestQuery.init_cmd n p);set (m0:=transition a m);
  set (q:=descend n b h p);set (m1:=run q m0);set (fin:=final_cmd n p 45).
 destruct (init_effect xs p m O A) as [L I];fold n a m0 in L,I.
 assert (LT:b+h<p) by (unfold b,p,tower,temp,h;lia).
 destruct (descend_result n b (parents xs) (edge_attr binding xs) h p (fun i=>i) (payloads xs) m0 LT
   (parent_lt_n xs) ltac:(auto)) as [J [V [W U]]].
 { intros j K i B;unfold m0;rewrite untouched by (change (b+j<>p);lia);exact (T j ltac:(change (j<=h);lia) i B). }
 { exact I. }
 fold q m1 in J,V,W,U.
 destruct (lookup_effect xs p 45 m1 V) as [K R].
 { intros i B;unfold m1,q;rewrite (keep_fixed _ p m0 40 (descend_writes _ _ _ _) ltac:(unfold p,temp;lia));
   unfold m0;rewrite untouched by (change (40<>p);unfold p,temp;lia);apply P;exact B. }
 fold n fin in K,R;assert (C:cs=a::q++[fin]) by reflexivity.
 split;[|rewrite C;cbn [run];rewrite run_app;exact R];split.
 - rewrite C;cbn [history];fold m0;constructor;[exact L|];rewrite history_app;fold m1;apply Forall_app;split;[exact J|constructor;[exact K|constructor]].
 - rewrite C;cbn [effort time];pose proof (append_charge q [fin]);unfold price;fold h;
 cbn [time effort a fin RAMForestQuery.init_cmd final_cmd width lane_program payload_count fold_right eqE minusE ltE budget expression_bound Nat.add Nat.max] in *;nia.
Qed.
Lemma action xs m k:3<=k<12 ->prepared xs m k-> let n:=length xs in let cs:=stages n k in paid n cs m /\at_bank xs (run cs m) k.
Proof.
 intros K P n cs;assert (I:In k (seq 3 9)) by (apply in_seq;lia);cbn in I;repeat (destruct I as [I|I];[subst k;clear K;shelve|]);contradiction.
 Unshelve.
 - destruct (parent_program xs 100 2 (temp n) 40 m ltac:(unfold n,temp;lia) ltac:(intros i I;apply (P 1);lia)) as [A [L [W T]]].
   change (stages n 3) with (RAMForestParent.program n 100 2 (temp n) 40) in cs;split;[|exact A];split;[exact L|].
   unfold cs,price;fold n in W,T;split;nia.
 - destruct (combined n (tags xs) (ends xs) 1 2 56 m (P 0 ltac:(lia)) (P 1 ltac:(lia))) as [L V].
   { intros i I;unfold ends;rewrite (proj2 (nth_error_None xs i) I);reflexivity. }
   split;[|exact V];split;[constructor;[exact L|constructor]|].
   change (effort [combine n 1 2 56]<=(n+1)*price n /\time [combine n 1 2 56]<=price n);
     unfold price;cbn [combine concatenate effort time width lane_program read_word ltE plusE minusE budget expression_bound Nat.add Nat.max];nia.
 - destruct (links xs binding 40 56 57 m (P 3 ltac:(lia)) (P 4 ltac:(lia))) as [L V];split;[|exact V].
   apply one_paid;[exact L|change (n<=n+1);lia|eapply Nat.le_trans;[apply (link_budget xs binding)|lia]].
 - destruct (links xs component 40 56 42 m (P 3 ltac:(lia)) (P 4 ltac:(lia))) as [L V];eapply owner_group.
   + reflexivity.
   + reflexivity.
   + apply (link_budget xs component).
   + exact L.
   + exact V.
   + intros i I;pose proof (link_le xs i);lia.
 - destruct (rank_linked xs 40 1 43 m (P 3 ltac:(lia)) (P 0 ltac:(lia))) as [L V];eapply owner_group.
   + reflexivity.
   + reflexivity.
   + cbn [rank_link lane_program budget expression_bound eqE Nat.max Nat.add];lia.
   + exact L.
   + exact V.
   + intros i I;pose proof (rank_parent_le xs i);lia.
 - exact (cast_phase xs m (P 0 ltac:(lia))).
 - exact (tower_phase xs m (P 3 ltac:(lia)) (P 5 ltac:(lia))).
 - exact (depth_phase xs m (P 9 ltac:(lia))).
 - exact (lookup_phase xs m (P 0 ltac:(lia)) (P 2 ltac:(lia)) (P 3 ltac:(lia)) (P 9 ltac:(lia))).
Qed.
Definition reads n t p:=match t with
 |0=>p=1|1=>p=2|2=>p=3|3=>p=40|4=>p=56|5=>p=57|6=>p=42|7=>p=43|8=>p=44
 |9=>tower n<=p<=tower n+scan_depth n |10=>p=41|11=>p=45|_=>False end.
Definition writes n k p:=match k with
 |3=>p=40 \/ 100<=p|4=>p=56|5=>p=57|6=>p=42|7=>p=43|8=>p=59 \/ p=44
 |9=>tower n<=p<=tower n+scan_depth n |10=>p=41|11=>p=temp n \/p=45|_=>False end.
Lemma observe xs t a b : t<12 ->(forall p,reads (length xs) t p->forall i,b p i=a p i) ->at_bank xs a t->at_bank xs b t.
Proof.
 intros K;assert (I:In t (seq 0 12)) by (apply in_seq;lia);cbn in I;repeat (destruct I as [I|I];[subst t;shelve|]);contradiction.
 Unshelve.
 all: intros E V;cbn [at_bank reads] in E,V |- *;try solve [intros i;rewrite E by reflexivity;apply V].
 all: try solve [intros i I;rewrite E by reflexivity;apply V;exact I].
 intros j J i I;rewrite E by lia;apply V;assumption.
Qed.
Lemma no_overlap n k t p:3<=k<12->t<k->reads n t p->writes n k p->False.
Proof.
 intros K T;assert (I:In k (seq 3 9)) by (apply in_seq;lia);assert (J:In t (seq 0 11)) by (apply in_seq;lia).
 cbn in I,J;repeat (destruct I as [I|I];[subst k;shelve|]);contradiction.
 Unshelve. all: repeat (destruct J as [J|J];[subst t;first [lia|shelve]|]);contradiction.
 Unshelve. all: cbn [reads writes];unfold tower,temp;lia.
Qed.
Definition constrained cs (Q:nat->Prop):=Forall (fun c=>Q (destination c)) cs.
Lemma parent_min_writes n b r Q:(forall j,b<=j<=b+r->Q j)->constrained (RAMForestParent.table n b r) Q.
Proof.
 induction r;intros C;[constructor|];cbn [RAMForestParent.table];apply Forall_app;split;[apply IHr;intros;apply C;lia|].
 constructor;[apply C;change (b<=b+S r<=b+S r);lia|constructor].
Qed.
Lemma weights_writes n b r Q:(forall j,b<=j<=b+r->Q j)->constrained (RAMForestQuery.table n b r) Q.
Proof.
 induction r;intros C;[constructor|];cbn [RAMForestQuery.table];apply Forall_app;split;[apply IHr;intros;apply C;lia|].
 constructor;[apply C;change (b<=b+S r<=b+S r);lia|constructor].
Qed.
Lemma powers_writes n p h (Q:nat->Prop):Q p->constrained (powers n p h) Q.
Proof. intro H;induction h;[constructor|constructor;assumption]. Qed.
Lemma change_of (xs:list record) k:3<=k<12->let n:=length xs in constrained (stages n k) (writes n k).
Proof.
 intros K n;assert (I:In k (seq 3 9)) by (apply in_seq;lia);cbn in I;repeat (destruct I as [I|I];[subst k;clear K;shelve|]);contradiction.
 Unshelve.
 - change (constrained (RAMForestParent.program n 100 2 (temp n) 40) (fun p=>p=40 \/100<=p)).
   unfold RAMForestParent.program;constructor;[right;reflexivity|];apply Forall_app;split.
   + apply (parent_min_writes n 100 (scan_depth n) (fun p=>p=40 \/100<=p));intros;right;lia.
   + constructor;[right;change (100<=temp n);unfold temp;lia|];apply Forall_app;split.
     * eapply Forall_impl;[|apply search_fixed];cbn;intros c E;right;rewrite E;unfold temp;lia.
     * constructor;[left;reflexivity|constructor].
 - constructor;[reflexivity|constructor].
 - constructor;[reflexivity|constructor].
 - constructor;[reflexivity|apply powers_writes;reflexivity].
 - constructor;[reflexivity|apply powers_writes;reflexivity].
 - constructor;[left;reflexivity|];apply Forall_app;split;[apply powers_writes;left;reflexivity|constructor;[right;reflexivity|constructor]].
 - constructor;[cbn [writes stages concatenate destination];lia|apply (weights_writes n (tower n) (scan_depth n) (writes n 9));intros;assumption].
 - constructor;[reflexivity|constructor].
 - constructor;[left;reflexivity|];apply Forall_app;split;[eapply Forall_impl;[|apply descend_writes];cbn;intros c E;left;exact E|constructor;[right;reflexivity|constructor]].
Qed.
Lemma next xs k m:3<=k<12->prepared xs m k-> let n:=length xs in let cs:=stages n k in prepared xs (run cs m) (S k) /\paid n cs m.
Proof.
 intros K P n cs;destruct (action xs m k K P) as [L H];split;[|exact L].
 intros t T;destruct (Nat.eq_dec t k) as [->|N];[exact H|];apply (observe xs t m);[lia| |apply P;lia].
 intros p O;apply prefix_retained;pose proof (change_of xs k K) as C;eapply Forall_impl;[|exact C];
 intros c V D;subst p;exact (no_overlap n k t (destination c) K ltac:(lia) O V).
Qed.
Lemma chain xs l:forall k m,3<=k ->k+l<=12->prepared xs m k->let n:=length xs in let cs:=flat_map (stages n) (seq k l) in
 prepared xs (run cs m) (k+l) /\Forall legal_stage (history cs m) /\effort cs<=l*((n+1)*price n) /\time cs<=l*price n.
Proof.
 induction l;intros k m A B P n cs;[rewrite Nat.add_0_r;split;[exact P|];split;[constructor|split;reflexivity]|].
 destruct (next xs k m ltac:(lia) P) as [V [L [W T]]];destruct (IHl (S k) (run (stages n k) m) ltac:(lia) ltac:(lia) V) as [Z [J [Q U]]].
 unfold cs;cbn [seq flat_map];rewrite run_app,history_app;replace (k+S l) with (S k+l) by lia;split;[exact Z|];split;[apply Forall_app;auto|].
 pose proof (append_charge (stages n k) (flat_map (stages n) (seq (S k) l)));fold n in W,T,Q,U;cbn [Nat.mul];split;lia.
Qed.
Theorem forest_execute xs m:(forall i,m 1 i=tags xs i)->(forall i,m 2 i=ends xs i)->(forall i,m 3 i=args xs i)->
 let n:=length xs in let cs:=forest n in let z:=run cs m in prepared xs z 12 /\Forall legal_stage (history cs m) /\
 effort cs<=9*((n+1)*price n) /\time cs<=9*price n.
Proof.
 intros T E A;apply (chain xs 9 3 m ltac:(lia) ltac:(lia)).
 intros [|[|[|k]]] H;cbn [at_bank];assumption || lia.
Qed.
