From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier
 PRAMInline PRAMInlineProgram PRAMOperands PRAMRectFirst PRAMRectExact PRAMViews PRAMChecks PRAMRagged PRAMPieces PRAMPattern PRAMRows
 PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMRetain PRAMOpenEmit PRAMOpenResult PRAMDispatch.
Import ListNotations.

Lemma map_read {A B} (f:A->B) x d def i:i<length x->nth i (map f x) def=f (nth i x d).
Proof. intro I;rewrite (nth_indep _ _ (f d)) by (now rewrite length_map);apply map_nth. Qed.
Definition reads_at (s:store) a (cells:list Streaming.cell):=forall k,k<length cells->let x:=nth k cells default_cell in
 s 96 (a+k)=token_word (fst x) /\s 97 (a+k)-s 97 a=snd x.
Lemma memory_reads w top rows sizes s p t:memory_image w top rows sizes s->resident rows p t->reads_at s p (annotate 0 t).
Proof.
 intros [[Tok _] [_ Fields]] R;pose proof (rebase_resident rows p t 0 R) as E;destruct R as [ambient [B Pl]];
 unfold reads_at;intros k K;rewrite annotations,annotated_size in K;cbv zeta;rewrite <-E;unfold rebased;cbv zeta;
 set (base:=nth p (map snd rows) 0);
 assert (Cut:k<length (BlockNames.slice rows p (ClosedTarget.size t))) by (rewrite (exact_length _ _ _ B);exact K);
 match goal with |-context[nth k (map ?f ?ls) ?def]=>
 set (got:=nth k (map f ls) def);assert (Reading:got=f (nth k ls default_cell)) by (exact (map_read f ls default_cell def k Cut));
 change (s 96 (p+k)=token_word (fst got) /\s 97 (p+k)-s 97 p=snd got);rewrite Reading end;
 rewrite (nested_read rows default_cell p (ClosedTarget.size t) k K B);
 cbn [fst snd Nat.add];rewrite (proj1 (Fields p ltac:(pose proof (MarkedCursor.tree_positive t);lia))),
 (proj1 (Fields (p+k) ltac:(lia)));unfold base;rewrite (read_map snd rows default_cell) by lia;
 split;[rewrite Tok by (unfold section_text;rewrite length_map;lia);unfold section_text;replace (rank_token 0) with (fst default_cell) by reflexivity;rewrite map_nth|];reflexivity.
Qed.
Lemma read_changed s z a cells:reads_at s a cells->(forall p,p=96\/p=97->forall k,z p k=s p k)->reads_at z a cells.
Proof. intros R E k K;cbv zeta;rewrite !E by auto;apply R,K. Qed.
Lemma local_instruction tok d b:PRAMPattern.local_piece b (tok,d)=PRAMInlineProgram.literal (tok,d-b).
Proof. destruct tok as [r|j|i|o];unfold local_piece,PRAMInlineProgram.literal,instruction;simpl fst;simpl snd;try reflexivity;destruct (Nat.compare i (d-b)) eqn:E;cbn;rewrite ?E;reflexivity. Qed.
Definition packed q cap:=packing q cap++pieces cap.
Lemma packed_at q cap s r arg body t:
 r<q->prefix (s 217) q<=cap->s 217 r=t->s 233 r=length body->s 235 r=length arg->
 reads_at s (s 234 r) arg->reads_at s (s 222 r) body->
 let a:=prefix (s 217) r in let z:=semantics (packed q cap) s in
 before (z 218) r=a /\z 218 r=a+t /\a+t<=cap /\
 (forall k,k<t->z 220 (a+k)=r /\z 221 (a+k)=k) /\
 (forall k,k<t->k<length body->z 228 (a+k)=PRAMInlineProgram.body_words body k /\z 227 (a+k)=snd (nth k body default_cell)) /\
 reads_at z (z 234 r) arg /\
 forall p,p<218 \/221<p<225 \/228<p->forall i,z p i=s p i.
Proof.
 intros R Room Width Body Arg RA RB a z;set (p:=semantics (packing q cap) s);
 assert (Z:z=semantics (pieces cap) p) by (unfold z,packed;now rewrite semantic_app).
 destruct (pack_store q cap s) as [Ends [_ Keep]];fold p in Ends,Keep;
 assert (Clean:forall d,d<225\/228<d->forall i,z d i=p d i) by (intros;rewrite Z;apply (PRAMRetain.outside _ _ _ d (pieces_interval cap));assumption).
 assert (Old:forall d,d<218\/221<d<225\/228<d->forall i,z d i=s d i) by (intros;rewrite Clean,Keep by lia;reflexivity).
 assert (StartRow:before (z 218) r=a) by (destruct r;[reflexivity|cbn [before];rewrite Clean,Ends by lia;reflexivity]).
 assert (End:z 218 r=a+t) by (rewrite Clean,Ends by lia;unfold a;cbn [prefix];lia).
 assert (Cut:a+t<=cap) by (pose proof (prefix_mono (s 217) (S r) q ltac:(lia));unfold a;cbn [prefix] in H;lia).
 split;[exact StartRow|];split;[exact End|];split;[exact Cut|];split.
 - intros k K;destruct (pack_at q cap s r k R ltac:(lia) Room) as [_ [Owner Offset]];fold a p in Owner,Offset;rewrite !Clean by lia;auto.
 - split.
   + intros k K B;destruct (pack_at q cap s r k R ltac:(lia) Room) as [I [Owner Offset]];fold a p in I,Owner,Offset.
     destruct (RB k B) as [Word Dep];set (x:=nth k body default_cell) in *;
     assert (Read:p 96 (p 222 r+k)=token_word (fst x)) by (rewrite !Keep by lia;exact Word).
     destruct (pieces_execute cap p (a+k) r k I Owner Offset (fst x) Read) as [D V];rewrite Z;
     rewrite D,V,!Keep,local_instruction by lia;rewrite Dep;unfold PRAMInlineProgram.body_words;fold x;destruct x;auto.
   + split;[rewrite Old by lia;eapply read_changed;[exact RA|intros;apply Old;lia]|exact Old].
Qed.
Lemma singleton_result q cap u v r:r<q->let a:=before (u 218) r in let n:=u 217 r in
 u 218 r=a+n->a+n<=cap->
 (forall d,d=217\/d=218\/d=233\/d=239->forall j,v d j=u d j)->
 (forall j,j<n->v 230 (a+j)=u 230 (a+j) /\v 247 (a+j)=u 247 (a+j))->
 semantics (result q cap) v 249 r=semantics (result q cap) u 249 r.
Proof. intros R a n End Room Shared Lane;
 assert (Start:before (v 218) r=a) by (destruct r;[reflexivity|cbn [before];apply Shared;auto]);
 assert (Sum:forall j,before (v 239) j=before (u 239) j) by (intros [|j];[reflexivity|cbn [before];apply Shared;auto]);
 pose proof (result_value q cap v r R) as V;rewrite Start,(Shared 217),(Shared 218) in V by auto;fold n in V;
 specialize (V End Room);cbv zeta in V;rewrite V;pose proof (result_value q cap u r R End Room) as U;cbv zeta in U;rewrite U;
 fold a n;rewrite !Sum,(Shared 233) by auto;f_equal;f_equal;apply same_all;intros j I;apply in_seq in I;
 destruct (Lane j ltac:(lia)) as [T K];now rewrite T,K.
Qed.
