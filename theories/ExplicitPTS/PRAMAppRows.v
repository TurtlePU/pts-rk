From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Framing CompactScope CompactRecords PairSchedule
 PRAMClosed PRAMNames PRAMTables PRAMClassifier PRAMApply PRAMPattern PRAMRows PRAMBatch PRAMDispatch PRAMDirectory PRAMMatrixFile
 PRAMOperands PRAMRectFirst PRAMRectExact PRAMViews PRAMChecks PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix
 PRAMWords PRAMWordEval PRAMAtomic PRAMAtomicRun PRAMBaseData PRAMSourceCode PRAMOrdinaryRows PRAMRectangle PRAMCache PRAMFreshRun
 PRAMApplication PRAMAppDecision PRAMCacheReads PRAMController PRAMProbeLevels PRAMPaths RAMForestDirectory.
Import ListNotations.

Definition classified_rows q cap n s:=semantics (fresh_jobs q++compare_rows q cap n) s.
Lemma classified_keeps q cap n s d:(d<217\/242<d)->forall j,classified_rows q cap n s d j=s d j.
Proof. intros P j;unfold classified_rows;rewrite semantics_cat,rect_keeps,fresh_keeps by lia;reflexivity. Qed.
Lemma classified_width q cap n s p i:242<p->width_word (classified_rows q cap n s) (classified_rows q cap n s p i)=width_word s (s p i).
Proof. intro P;rewrite classified_keeps by lia;apply width_kept;intros;apply classified_keeps;lia. Qed.
Local Opaque PRAMKernels.semantics PRAMKernels.step.
Theorem fresh_application q cap w top rows sizes s r b arg T:r<q->s 320 r=4->s 321 r=4->
 prefix (fresh_width s) q<=cap->PRAMNames.fits w (section_text rows)->Forall (fun c=>snd c<top) rows->memory_image w top rows sizes s->
 width_word s (s 322 r)=ClosedTarget.size b->width_word s (s 323 r)=ClosedTarget.size arg->width_word s (s 325 r)=ClosedTarget.size T->
 resident rows (s 322 r/2) b->PRAMPaths.placed (section_text rows) (s 323 r/2) arg->target_region rows sizes (s 325 r/2) T->ClosedTarget.closed 0 T->
 let z:=classified_rows q cap (length rows) s in let result:=semantics (apply_jobs q (length rows)) z 275 r in
 PRAMAtomicRun.binary result /\(result=1<->substitute 0 arg b=T).
Proof.
 intros R Op Kind Room Fits Depth IM Body Arg Target Resident Pl Region Closed z result;
 assert (K:forall d,d<217\/242<d->forall j,z d j=s d j) by (intros;apply classified_keeps;lia).
 assert (Bank:word_bank w (section_text rows) z) by (apply (bank_trans w (section_text rows) s z);[intros;apply K;lia|apply IM]).
 apply (application_answer q w top rows sizes z r b arg T (s 325 r/2) R Fits Depth Bank);
 try (unfold z;rewrite classified_width by lia;assumption).
 - rewrite K by lia;exact Pl.
 - intro Small;split;auto;split;auto;destruct (fresh_class q cap w top rows sizes s r b T R Op Kind Room Closed Small Fits Depth IM Body Target Resident Region) as [Tag Addr];fold z in Tag,Addr;
   unfold oracle_columns,query_tag,query_addr,query_len;rewrite (K 320 ltac:(lia)),Op;cbn [Nat.eqb];auto.
Qed.

Theorem cached_application xs f s ec es ep el w top q ext r k src tgt bx dy arg:
 represents xs f->scoped_file f=true->prefix_ok xs s 55->
 let d:=PRAMDirectory.arena xs f ec es ep el w top in let rows:=PRAMDispatch.rows d in let sizes:=PRAMDispatch.ends d in
 let n:=length xs in let h:=S (Nat.sqrt n) in let table:=semantics (table_program n h (3*(n+1)*h) (length rows)) s in
 let z:=classified_rows q ext (length rows) table in r<q->s 320 r=5->s 327 r=k->k<n->site_at xs k=(src,tgt)->
 nth_error (catalog_rows d) src=Some (Some bx)->nth_error (catalog_rows d) tgt=Some (Some dy)->
 PRAMNames.fits w (section_text rows)->Forall (fun c=>snd c<top) rows->memory_image w top rows sizes s->
 width_word s (s 322 r)=ClosedTarget.size (codomain bx)->width_word s (s 325 r)=ClosedTarget.size (domain dy)->
 width_word s (s 323 r)=ClosedTarget.size arg->PRAMPaths.placed (section_text rows) (s 323 r/2) arg->
 let result:=semantics (apply_jobs q (length rows)) z 275 r in PRAMAtomicRun.binary result /\(result=1<->substitute 0 arg (codomain bx)=domain dy).
Proof.
 intros X Scope Dir d rr sz n h m z R Op Owner K Site Src Tgt Fit Depth IM Body Target Arg Pl result;
 assert (M:forall p,p<211\/287<p->forall j,m p j=s p j) by (intros;apply table_keeps;lia).
 assert (P:forall p,p<217\/242<p->forall j,z p j=m p j) by (intros;apply classified_keeps;lia).
 assert (Old:forall p,p<211\/287<p->forall j,z p j=s p j) by (intros;rewrite P,M by lia;reflexivity).
 assert (W:forall p,287<p->width_word z (z p r)=width_word s (s p r)) by (intros;rewrite Old by lia;apply width_kept;intros;apply Old;lia).
 assert (Bank:word_bank w (section_text rr) z) by (apply (bank_trans w (section_text rr) s z);[intros;apply Old;lia|apply IM]).
 apply (application_answer q w top rr sz z r _ _ _ (domain_start dy) R Fit Depth Bank);try (rewrite W by lia;assumption).
 - rewrite Old by lia;exact Pl.
 - intro Small;destruct (directory_layout xs f ec es ep el w top X Scope dy (nth_error_In _ _ Tgt)) as [(pre&post&front&back&lev&Pos&Align&Cells&Sizes) Closed].
   split;[exists pre,post,front,back,lev;auto|split;auto].
   destruct (cached_reply xs f s ec es ep el w top k src tgt bx dy X Scope Dir K Site Src Tgt Fit Depth IM Small) as [Hit [Tag Fields]];fold n h d rr m in Hit,Tag,Fields;
   unfold oracle_columns,query_tag,query_addr,query_len;rewrite (Old 320 ltac:(lia)),Op,(Old 327 ltac:(lia)),Owner;cbn [Nat.eqb];rewrite !P by lia;
   now rewrite (proj2 (Nat.eqb_neq _ _) Hit).
Qed.
