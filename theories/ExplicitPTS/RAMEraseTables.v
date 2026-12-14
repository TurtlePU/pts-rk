From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget PRAMScan PRAMProgram PRAMState MachineRun MachinePorts BankLayout
 PRAMNames PRAMViews PRAMTables PRAMClassifier PRAMClosed PRAMClassifyProgram PRAMNamePorts PRAMScopePorts PRAMChecks PRAMRectMiddle PRAMRectExact
 RankCost RankBlocks RadixMachine RAMForestDriver RAMEraseColumns RAMEraseProgram RAMEraseArena.
Import ListNotations.
Definition local n w top:=let h:=scan_depth n in PRAMScopePorts.columns n top h++PRAMNamePorts.levels n w h.
Definition relocate p:=300+p.
Definition prepare n:=[copy n 96 300;copy n 97 305].
Definition tables n w top:=prepare n++map (rename relocate) (local n w top).
Lemma scopes_write n top h:Forall (fun c=>destination c=6 \/destination c=7) (PRAMScopePorts.columns n top h).
Proof. induction h;[constructor;[left;reflexivity|constructor;[right;reflexivity|constructor]]|].
 cbn [PRAMScopePorts.columns];apply Forall_app;split;[exact IHh|constructor;[left;reflexivity|constructor;[right;reflexivity|constructor]]]. Qed.
Lemma sort_small n w:Forall (fun c=>destination c<=4) (sorting n 1 2 w).
Proof. induction w;[constructor|cbn [sorting];apply Forall_app;split;[exact IHw|]].
 unfold partition_pass;constructor;[cbn;lia|];apply Forall_app;split;[eapply Forall_impl;[|apply scan_one];cbn;lia|].
 constructor;[cbn;lia|constructor]. Qed.
Lemma extend_small n w k:Forall (fun c=>destination c<=4) (PRAMNamePorts.extend n w k).
Proof. unfold PRAMNamePorts.extend,compress;apply Forall_app;split;[constructor;[cbn;lia|apply Forall_app;split;[apply sort_small|]]|];
 repeat (apply Forall_cons;[cbn;lia|]);apply Forall_nil. Qed.
Lemma names_write n w h:Forall (fun c=>destination c<=4) (PRAMNamePorts.levels n w h).
Proof. induction h;[apply extend_small|cbn [PRAMNamePorts.levels];apply Forall_app;split;[exact IHh|constructor;[cbn;lia|apply extend_small]]]. Qed.
Lemma tables_keep n w top m p:p<300 \/307<p->forall i,run (tables n w top) m p i=m p i.
Proof. intro P;apply prefix_retained;unfold tables,local;apply Forall_app;split.
 - unfold prepare;repeat (apply Forall_cons;[cbn;lia|]);constructor.
 - rewrite map_app;apply Forall_app;split;apply Forall_map;eapply Forall_impl;
   [|apply scopes_write| |apply names_write];intros c H;change (relocate (destination c)<>p);cbn beta in H;unfold relocate;lia.
Qed.
Lemma numeric_nth {A B} (f:A->B) d e xs i:i<length xs->nth i (map f xs) e=f (nth i xs d).
Proof. intro I;rewrite (nth_indep _ _ (f d)) by (now rewrite length_map);apply map_nth. Qed.
Lemma local_result w top rows m:let n:=length rows in
 (forall i,i<n->m 0 i=token_word (fst (nth i rows (rank_token 0,0))) /\m 5 i=snd (nth i rows (rank_token 0,0)))->
 let cs:=local n w top in let z:=run cs m in
 Forall legal_stage (history cs m) /\
 (forall k i,k<=scan_depth n->i<n->z 4 (k*n+i)=level_bank w (section_text rows) (k*n+i)) /\
 (forall k i,k<=scan_depth n->i<n->z 7 (k*n+i)=PRAMClosed.minimum top (map (binder_level top) rows) k i).
Proof.
 intros n A cs z;set (h:=scan_depth n);set (ss:=PRAMScopePorts.columns n top h);set (s:=run ss m);
 set (nn:=PRAMNamePorts.levels n w h);set (text:=section_text rows);set (lv:=map (binder_level top) rows).
 assert (Len:length text=n) by (unfold text,section_text,n;apply length_map).
 assert (LV:length lv=n) by (unfold lv,n;apply length_map).
 destruct (scope_ports top rows h m A) as [L [_ Min]];fold n h ss s lv in L,Min.
 assert (SG:forall p,p<>6->p<>7->forall i,s p i=m p i).
 { intros p P Q;apply prefix_retained;eapply Forall_impl;[|apply scopes_write];cbn;lia. }
 destruct (level_port w text h s) as [J [_ Names]].
 { intros i I;rewrite Len in I;rewrite SG by lia;unfold array;rewrite (numeric_nth token_word (rank_token 0)) by lia.
   unfold text,section_text;rewrite (numeric_nth fst (rank_token 0,0)) by exact I;exact (proj1 (A i I)). }
 rewrite Len in J,Names;fold nn in J,Names.
 change cs with (ss++nn);unfold z;change cs with (ss++nn);rewrite run_app,history_app;fold s.
 split;[apply Forall_app;auto|];split;[exact Names|].
 intros k i K I;rewrite prefix_retained by (eapply Forall_impl;[|apply names_write];cbn;lia).
 rewrite Min by assumption;rewrite <-LV;apply PRAMClassifyProgram.scope_read;lia.
Qed.
Lemma prep_result n m:let cs:=prepare n in let s:=run cs m in
 Forall legal_stage (history cs m) /\forall i,i<n->s 300 i=m 96 i /\s 305 i=m 97 i.
Proof.
 intros cs s;set (a:=copy n 96 300);set (m0:=transition a m);set (b:=copy n 97 305).
 destruct (copied n 96 300 m) as [L A];fold a m0 in L,A;destruct (copied n 97 305 m0) as [J B];fold b in J,B.
 split;[change (Forall legal_stage [as_stage a m;as_stage b m0]);constructor;[exact L|constructor;[exact J|constructor]]|].
 intros i I;change s with (transition b m0);rewrite B,untouched by discriminate;rewrite A;unfold m0;rewrite untouched by discriminate;
 rewrite (proj2 (Nat.ltb_lt i n) I);auto.
Qed.
Theorem tables_image xs m w top:meta xs m->let n:=stride xs in let cs:=tables n w top in let z:=run cs m in
 Forall legal_stage (history cs m) /\memory_image w top (physical_cells xs) (physical_widths xs) z.
Proof.
 intros [Values _] n cs z;set (rows:=physical_cells xs);set (ws:=physical_widths xs);set (text:=section_text rows);
 set (a:=prepare n);set (s:=run a m);set (small:=fun p=>s (relocate p):bank);set (f:=local n w top).
 destruct (stride_correct xs) as [Len Wid];fold rows ws n in Len,Wid;assert (LT:length text=n) by (unfold text,section_text;now rewrite length_map).
 destruct (prep_result n m) as [L C];fold a s in L,C.
 destruct (local_result w top rows small) as [J [Names Mins]].
 { intros i I;rewrite Len in I;unfold small;change (s 300 i=token_word (fst (nth i rows (rank_token 0,0))) /\s 305 i=snd (nth i rows (rank_token 0,0))).
   destruct (C i I) as [A B];rewrite A,B;split;[exact (Values tokens i I)|exact (Values depths i I)]. }
 rewrite Len in J,Names,Mins;fold f text in J,Names,Mins.
 destruct (relocated relocate ltac:(unfold relocate;intros;lia) f small s ltac:(intros p i;reflexivity)) as [Match Legal].
 assert (Proc:cs=a++map (rename relocate) f) by reflexivity.
 assert (Result:z=run (map (rename relocate) f) s) by (unfold z;rewrite Proc,run_app;reflexivity).
 assert (Keep:forall p,p<300->forall i,z p i=m p i) by (intros p B i;apply tables_keep;lia).
 split;[rewrite Proc,history_app;apply Forall_app;split;[exact L|apply Legal,J]|].
 unfold memory_image;fold text;rewrite Len;split;[split|split].
 - intros i I;rewrite LT in I;rewrite Keep by lia;unfold text,section_text;rewrite (numeric_nth fst (rank_token 0,0)) by lia;exact (Values tokens i I).
 - rewrite LT;intros k i K I;rewrite Result;change 304 with (relocate 4);rewrite Match;apply Names;assumption.
 - intros k i K I;rewrite Result;change 307 with (relocate 7);rewrite Match;apply Mins;assumption.
 - intros i I;rewrite !Keep by lia;split;[rewrite (numeric_nth snd (rank_token 0,0)) by lia;exact (Values depths i I)|].
   rewrite (nth_indep _ _ 1) by lia;exact (Values RAMEraseColumns.sizes i I).
Qed.
Definition table_bound n w:=let h:=scan_depth n in
 160*(h+1)+group_depth n w+h*(group_depth n (pair_bits n)+100)+72.
Lemma table_charge n w top:let cs:=tables n w top in time cs<=table_bound n w /\
 effort cs<=(scan_depth n+1)*(n+1)*table_bound n w.
Proof.
 intro cs;set (h:=scan_depth n);set (s:=PRAMScopePorts.columns n top h);set (f:=PRAMNamePorts.levels n w h).
 pose proof (scope_cost n top h) as [T E];fold s in T,E.
 pose proof (levels_time n w h) as B;fold f in B.
 pose proof (bounded_width _ _ (levels_width n w h _ (Nat.le_refl _))) as C;fold f in C.
 unfold cs,tables;rewrite !(proj1 (append_charge _ _)),!(proj2 (append_charge _ _)).
 destruct (rename_cost relocate (local n w top)) as [V W];rewrite V,W;unfold local;fold h s f;rewrite !(proj1 (append_charge _ _)),!(proj2 (append_charge _ _)).
 change (effort (prepare n)) with (n*4+(n*4+0));change (time (prepare n)) with (4+(4+0)).
 unfold table_bound;fold h;split;nia.
Qed.
