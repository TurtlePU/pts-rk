From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier
 PRAMOperands PRAMRectFirst PRAMRectMiddle PRAMRectEnd PRAMRectExact PRAMViews PRAMChecks PRAMPieces PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels
 PRAMMatrix PRAMRetain PRAMWords PRAMWordEval PRAMAtomic PRAMAtomicRun PRAMBaseData PRAMStepMark PRAMArrows PRAMMarkIndex
 PRAMWordViews PRAMSourceCode PRAMHeads PRAMDescriptors PRAMRangePort PRAMProbeLevels PRAMRectangle PRAMRectPhysical PRAMCache PRAMController
 PRAMClassifyProgram PRAMOrdinaryRows PRAMPattern.
Import ListNotations.

Definition fresh_width (s:store) r:=let body:=width_word s (s 322 r) in let target:=width_word s (s 325 r) in
 if (s 320 r=?4)&&(s 321 r=?4)&&(body<=?target) then body else 0.
Lemma fresh_keeps q s d:(d<217\/224<d)->forall j,semantics (fresh_jobs q) s d j=s d j.
Proof. intros P;apply (PRAMRetain.outside 217 224);auto;unfold interval,fresh_jobs;repeat constructor;cbn [PRAMRetain.target atrow port];lia. Qed.
Lemma fresh_setup q s i:i<q->let p:=semantics (fresh_jobs q) s in p 222 i=s 322 i/2 /\p 223 i=s 325 i/2 /\
 p 224 i=width_word s (s 325 i) /\p 217 i=fresh_width s i.
Proof.
 intros I z;set (p:=step (atrow q 222 (half (cell 322))) s);set (u:=step (atrow q 223 (half (cell 325))) p);set (v:=step (atrow q 224 (bsize (cell 325))) u);
 assert (Keep:forall d,d<>222->d<>223->d<>224->forall j,v d j=s d j) by (intros;unfold v,u,p;rewrite !at_other by lia;reflexivity).
 assert (Width:v 224 i=width_word s (s 325 i)) by (unfold v;rewrite at_self,evaluate_size by lia;cbn [cell value];unfold u,p;rewrite !at_other by lia;apply width_kept;intro;rewrite !at_other by lia;reflexivity).
 unfold z,fresh_jobs;cbn [semantics];fold p u v;rewrite !at_other by lia;split;[unfold v,u,p;rewrite !at_other,at_self by lia;reflexivity|];
 split;[unfold v,u;rewrite at_other,at_self by lia;cbn [cell value];unfold p;now rewrite at_other by lia|];split;[exact Width|].
 rewrite at_self by lia;cbn [mul value calculate];rewrite !tag_at_row,le_word,!evaluate_size;cbn [cell value];rewrite Width,!Keep by lia;
 rewrite (width_kept s v _ ltac:(intro;apply Keep;lia));unfold fresh_width;
 destruct (s 320 i=?4),(s 321 i=?4),(width_word s (s 322 i)<=?width_word s (s 325 i));cbn;lia.
Qed.
Lemma rect_phases q cap n:compare_rows q cap n=prefix_phases q cap++PRAMRectMiddle.metadata q n++final_phases q cap n.
Proof. unfold compare_rows,prefix_phases,PRAMRectMiddle.metadata,final_phases;now rewrite <-!app_assoc. Qed.
Lemma rect_keeps q cap n s d:(d<218\/242<d)->forall j,semantics (compare_rows q cap n) s d j=s d j.
Proof. intros P j;rewrite rect_phases,!semantics_cat,tails_keep,metadata_keep,initial_keep by lia;reflexivity. Qed.
Definition target_region rows sizes p t:=exists pre post front back ambient,p=length pre /\length front=length pre /\
 rows=pre++annotated ambient t++post /\sizes=front++PRAMClassifier.sizes t++back.
Definition reply (s:store) r answer:=s 242 r=field answer 0 /\(field answer 0=2->s 234 r=field answer 1 /\s 235 r=field answer 2).
Theorem fresh_class q cap w top rows sizes s r b t:r<q->s 320 r=4->s 321 r=4->prefix (fresh_width s) q<=cap->
 closed 0 t->ClosedTarget.size b<=ClosedTarget.size t->PRAMNames.fits w (section_text rows)->Forall (fun c=>snd c<top) rows->memory_image w top rows sizes s->
 width_word s (s 322 r)=ClosedTarget.size b->width_word s (s 325 r)=ClosedTarget.size t->resident rows (s 322 r/2) b->target_region rows sizes (s 325 r/2) t->
 let z:=semantics (fresh_jobs q++compare_rows q cap (length rows)) s in reply z r (lower (s 325 r/2) (classify b t)).
Proof.
 intros R Op Kind Capacity Closed FitsTarget Names Min Image B T Resident (pre&post&front&back&h&At&Align&Cells&Sizes) z;
 set (p:=semantics (fresh_jobs q) s);set (n:=length rows);set (a:=s 325 r/2);set (ps:=pattern 0 b);
 destruct (fresh_setup q s r R) as [Body [Target [Wid Charge]]];fold p a in Body,Target,Wid,Charge,At;rewrite T in Wid;
 assert (Len:length ps=ClosedTarget.size b) by apply pattern_size;
 assert (Count:length ps=p 217 r) by (rewrite Charge;unfold fresh_width;rewrite Op,Kind,B,T,(proj2 (Nat.leb_le _ _) FitsTarget);exact Len).
 assert (Room:prefix (p 217) q<=cap) by (erewrite prefix_agrees;[exact Capacity|intros j J;exact (proj2 (proj2 (proj2 (fresh_setup q s j J))))]).
 assert (Old:forall d,d<217\/224<d->forall j,p d j=s d j) by (intros;apply fresh_keeps;lia).
 assert (IM:memory_image w top rows sizes p) by (apply (image_transfer _ _ _ _ _ _ Image);intros;apply Old;lia).
 assert (Words:body_words p r ps) by (apply (pattern_placed _ _ _ _ _ _ _ IM);now rewrite Body).
 assert (Live:0<length ps<=p 224 r) by (rewrite Len,Wid;split;[apply MarkedCursor.tree_positive|exact FitsTarget]).
 assert (Range:p 223 r+p 224 r<=n) by (unfold n;rewrite Target,Wid,At,Cells,!length_app,annotated_size;lia).
 assert (Index:indices_valid rows sizes (p 223 r) (p 224 r)) by (rewrite Target,Wid,At,Cells,Sizes;apply subtree_index_valid;exact Align).
 pose proof (rectangular_answer q cap w top rows sizes p r ps R Room Live Count Range Index Words Names IM) as [V P].
 destruct (rectangular_run q cap n p) as [_ [Exec _]];fold n in V,P;rewrite (Exec 242 ltac:(lia)) in V;rewrite (Exec 234 ltac:(lia)),(Exec 235 ltac:(lia)) in P;
 assert (Exact:classify_ranges w top rows sizes (p 223 r) (p 224 r) ps=lower a (classify b t)) by
 (rewrite Target,Wid,At,Cells,Sizes;apply ranges_classify;[exact Align|rewrite <-Cells;exact Names|rewrite <-Cells;exact Min|exact Closed]);
 unfold reply,z;rewrite semantics_cat;fold p n a;rewrite Exact in V,P;auto.
Qed.
