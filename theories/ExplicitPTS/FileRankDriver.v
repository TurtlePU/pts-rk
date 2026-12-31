From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RAMParallelFrame RAMParents RAMScopeFields RAMScopeLanes
  RecordCodec RecordRequests RecordDecision FileBindings FileDecision RankLayout PhysicalHeads FileRanks RankCoverage RankComputed
  HeadProgram HeadColumns RankDriver RAMForestDriver RAMForestProgram RAMForestDirectory
  CompactScope CompactRecords CompactMachine PRAMScan PRAMProgram PRAMState MachineRun MachinePorts.
Import ListNotations.

(** The framing, forest, directory, head and rank commands run in one
    bank file. The rank input is the original word stream. *)
Lemma forest_inputs xs m:forest_view xs m->prefix_ok xs m 55->RankDriver.inputs xs (RAMScopeLanes.count xs) m.
Proof.
 intros P [T [E [A [C Fields]]]];split.
 - intros [] i I;first [apply T|apply E|apply A|apply (P 10 ltac:(lia))|apply (P 11 ltac:(lia))|apply (P 8 ltac:(lia))];auto.
 - split;[exact C|split;[apply (P 3 ltac:(lia))|apply (P 7 ltac:(lia))]].
Qed.
Lemma rank_keeps n h m p:p<100->forall i,run (RankDriver.program n h) m p i=m p i.
Proof.
 intros P i;unfold RankDriver.program,RankDriver.columns,preparation,RankAssembly.blocks;rewrite !run_app.
 assert (K:forall cs s,run (map (rename base) cs) s p i=s p i).
 { induction cs;intros;cbn [map run];auto;rewrite IHcs;apply untouched;cbn [rename destination];unfold base;lia. }
 rewrite K;repeat rewrite run_app;cbn [run];repeat rewrite untouched by (cbn [RankDriver.copy HeadProgram.command RankAssembly.close_cmd RankAssembly.main_cmd RankAssembly.slot_cmd destination];lia).
 apply gather_keeps;lia.
Qed.
Definition rank_check words k:=preprocess words k++RankDriver.program (words/4) (scan_depth (words/4)).
Definition bound n:=let h:=scan_depth n in charge n+2*RankDriver.cost h.
Theorem words_to_ranks ws m k:(forall i,m 0 i=array ws i)->
 let xs:=records ws in let n:=length xs in let h:=scan_depth n in let cs:=rank_check (length ws) k in let s:=run cs m in
 s 5 0=Nat.b2n (aligned ws && framed k xs) /\
 (forall j,S j<=ends xs j<=n->s 207 j=optional_word (computed xs (file_indices xs (RAMScopeLanes.count xs)) h j)) /\
 Forall legal_stage (history cs m) /\effort cs<=(n+1)*bound n /\time cs<=bound n.
Proof.
 intros Input xs n h cs s;assert (N:length ws/4=n) by (unfold n,xs,records;now rewrite length_map,length_seq).
 set (prep:=preprocess (length ws) k);set (u:=run prep m).
 destruct (preprocessing_from_words ws m k Input) as [Frame [F [D [Outside [L [W T]]]]]];fold xs n prep u in Frame,F,D,L,W,T.
 assert (I:RankDriver.inputs xs (RAMScopeLanes.count xs) u) by (apply forest_inputs;assumption).
 destruct (run_ranks xs _ h u (covers n) I) as [R [J _]].
 assert (Cap:2^h<=2*(n+1)) by (unfold h,scan_depth;rewrite Nat.pow_succ_r';destruct n as [|n];[cbn;lia|pose proof (Nat.log2_spec (S n) ltac:(lia));lia]).
 unfold s,cs,rank_check;rewrite N;fold prep h;rewrite run_app,history_app;fold u.
 split;[rewrite rank_keeps by lia;exact Frame|];split;[exact R|];split;[apply Forall_app;split;[exact L|exact J]|].
 destruct (append_charge prep (RankDriver.program n h)) as [S V];rewrite S,V;pose proof (static_cost n h (covers n));unfold bound;fold h;split;nia.
Qed.
Definition decode_rank v:=match v with 0=>None |S x=>Some x end.
Lemma rank_record xs k p : framed k xs=true ->tag_at xs p=Some ePi ->S p<=ends xs p<=length xs.
Proof.
 intros F Op;unfold tag_at in Op;destruct (nth_error xs p) as [[tag last]|] eqn:C;[|discriminate].
 change (tag=Some ePi) in Op;subst tag;assert (P:p<length xs) by (apply nth_error_Some;congruence).
 pose proof (every_record _ _ F p ltac:(lia)) as K;unfold local_ok in K;rewrite C in K;cbn [layout snd walk] in K.
 destruct (header xs Framing.term (S p)) as [q|] eqn:Q;[|discriminate];destruct (header xs Framing.term q) as [r|] eqn:R;[|discriminate].
 apply header_spec in Q as [? [_ [_ Q]]];apply header_spec in R as [? [_ [_ R]]];apply Nat.eqb_eq in K;unfold ends;rewrite C;cbn [limit];lia.
Qed.
Lemma source_word xs k D h s:framed k xs=true->
 (forall p,S p<=ends xs p<=length xs->s 207 p=optional_word (computed xs D h p))->forall a p,
 contents a (fun i=>decode_rank (s 207 i)) (RecordRequests.source xs D p)=contents a (computed xs D h) (RecordRequests.source xs D p).
Proof.
 intros F V a p;unfold RecordRequests.source;destruct (tag_at xs p) as [t|] eqn:K;[destruct t|];try reflexivity;
 repeat match goal with |-context[if ?b then _ else _]=>destruct b end;try reflexivity.
 cbn [contents];rewrite (V _ (rank_record _ _ _ F K));destruct (computed xs D h p);reflexivity.
Qed.
Lemma all_equal {A} (f g:A->bool) xs:(forall i,f i=g i)->forallb f xs=forallb g xs.
Proof. induction xs;intro H;cbn [forallb];auto;now rewrite H,IHxs. Qed.
Theorem physical_file_ranks ws m f a : (forall i,m 0 i=array ws i)->let xs:=records ws in
 CompactRecords.represents xs f->scoped_file f=true->reads_raw xs a->reads_proofs xs a->reads_paths xs a->
 let cs:=rank_check (length ws) Framing.library in let s:=run cs m in let D:=file_indices xs (entries f) in
 forallb (at_record xs D a (fun i=>decode_rank (s 207 i))) (seq 0 (length xs))=accepted (out (verify f)).
Proof.
 intros M xs X S Raw Codes Paths cs s D;destruct (words_to_ranks ws m Framing.library M) as [_ [R _]];fold xs cs s in R.
 rewrite (file_count _ _ X) in R;fold D in R.
 pose proof (proj2 (framing_exact _ _) (proj1 X)) as F;set (h:=scan_depth (length xs)).
 pose proof (source_word xs _ D h s F R a) as Q.
 assert (T:forall d,test xs D a (fun i=>decode_rank (s 207 i)) d=test xs D a (computed xs D h) d) by (intros [];cbn [test];now rewrite ?Q).
 rewrite <-(file_with_computed_ranks xs a f h (covers _) X S Raw Codes Paths);fold D.
 apply all_equal;intros i;unfold at_record;apply all_equal;exact T.
Qed.
