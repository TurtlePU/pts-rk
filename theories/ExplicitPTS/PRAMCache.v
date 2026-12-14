From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget PairSchedule PRAMScan PRAMProgram PRAMState MachineRun PRAMNames PRAMTables
 PRAMClosed PRAMViews PRAMRows PRAMPattern PRAMClassifier PRAMClassifyProgram PRAMOperands PRAMRectFirst PRAMRectExact
 PRAMBatch PRAMDirectory PRAMDispatch PRAMMatrixFile PRAMMatrix PRAMExpressions PRAMKernels PRAMRagged
 Framing RecordRequests CompactScope CompactRecords RAMForestDirectory OperandArena RawIntervals PRAMColumns PRAMRetain
 PRAMProbeLevels PRAMRectangle PRAMRectPhysical.
Import ListNotations.

Definition remember_rows q:=
 [atrow q 285 (PRAMMatrix.cell 242);atrow q 286 (PRAMMatrix.cell 234);atrow q 287 (PRAMMatrix.cell 235)].
Definition heads n e h:=PRAMMatrix.layout e h++[atrow n 284 (selector (stride e) h)]++physical_args (row_count e h).
Definition table_program n h cap stride0:=let e:=scan_depth n in let q:=row_count e h in
 heads n e h++compare_rows q cap stride0++remember_rows q.
Lemma matrix_immutable bits h s p:p<211 \/217<p->forall i,semantics (PRAMMatrix.layout bits h) s p i=s p i.
Proof. intro P;apply (PRAMRetain.outside 211 217);auto;unfold interval,PRAMMatrix.layout,coords,header;cbn [List.app];fixed_list;cbv beta iota zeta delta [target atrow port];lia. Qed.
Lemma args_immutable q s p:p<222 \/224<p->forall i,semantics (physical_args q) s p i=s p i.
Proof. intro P;apply (PRAMRetain.outside 222 224);auto;unfold interval,physical_args;fixed_list;cbv beta iota zeta delta [target atrow port];lia. Qed.
Lemma heads_input n bits h s p:(p<211 \/217<p<222 \/224<p) ->p<>284->forall i,semantics (heads n bits h) s p i=s p i.
Proof. intros P B i;unfold heads;rewrite !semantics_cat,args_immutable by lia;cbn [semantics];rewrite at_other by lia;apply matrix_immutable;lia. Qed.
Lemma heads_row n bits h s r:r<row_count bits h->
 let z:=semantics (heads n bits h) s in let key:=row_keys s bits h r in
 z 222 r=s 50 (fst key) /\z 223 r=s 49 (snd key) /\z 224 r=s 51 (snd key) /\z 217 r=lane_count s bits h r.
Proof.
 intros R z key;set (m:=semantics (PRAMMatrix.layout bits h) s);set (p:=PRAMKernels.step (atrow n 284 (selector (stride bits) h)) m).
 assert (Z:z=semantics (physical_args (row_count bits h)) p) by (unfold z,heads;rewrite !semantics_cat;reflexivity).
 destruct (physical_args_read _ p r R) as [A [B C]];rewrite Z;rewrite A,B,C,args_immutable by lia;unfold p;rewrite !at_other by lia.
 destruct (coordinates bits h s r R) as [Src [Tgt Len]];fold m key in Src,Tgt;fold m in Len;rewrite Src,Tgt,Len;
 unfold m;rewrite !matrix_immutable by lia;auto.
Qed.
Lemma heads_budget xs f s h:represents xs f->prefix_ok xs s 55->
 let n:=length xs in let e:=scan_depth n in
 prefix (semantics (heads n e h) s 217) (row_count e h)<=3*(n+1)*h.
Proof. intros X D n e;erewrite prefix_agrees;[|intros r R;exact (proj2 (proj2 (proj2 (heads_row n e h s r R))))];pose proof (matrix_capacity e h s) as C;cbv zeta in C;
 destruct (power_band n) as [N B];fold e in N,B;pose proof (body_total xs f s (stride e) X D N) as W;change (prefix (body_weights s) (stride e)<=n) in W;nia.
Qed.
Lemma image_transfer w top rows sizes s p:memory_image w top rows sizes s->
 (forall k,k=96 \/k=97 \/k=98 \/k=304 \/k=307->forall i,p k i=s k i)->memory_image w top rows sizes p.
Proof. intros [[Tokens Names] [Minimum Fields]] E;split.
 - split;intros;rewrite E by auto;auto.
 - split;[intros h j H J;rewrite E by auto;apply Minimum;assumption|].
   intros i I;rewrite (E 97),(E 98) by auto;apply Fields,I.
Qed.
Lemma directory_fields xs f s j product:represents xs f->prefix_ok xs s 55->j<entries f->
 nth_error (table xs f) j=Some (Some product)->
 s 50 j=body_start product /\ s 49 j=domain_start product /\s 51 j=ClosedTarget.size (domain product) /\s 52 j=ClosedTarget.size (codomain product).
Proof.
 intros X D J E;pose proof (physical_columns xs f s X D) as [G [Size [Fields Sites]]];rewrite table_count in Size.
 unfold table in E;rewrite row_lookup in E by auto;injection E as Row;destruct D as [_ [_ [_ [_ Bank]]]].
 pose proof (directory_row xs f j cod_start X J) as C;pose proof (directory_row xs f j dom_start X J) as A;
 pose proof (directory_row xs f j dom_len X J) as N;pose proof (directory_row xs f j cod_len X J) as M.
 rewrite Row in C,A,N,M;rewrite (Bank 50),(Bank 49),(Bank 51),(Bank 52) by lia;unfold absent;
 rewrite (proj2 (Nat.ltb_lt j (length xs)) ltac:(lia));exact (conj C (conj A (conj N M))).
Qed.
Lemma saved q s j:j<q->let z:=semantics (remember_rows q) s in z 285 j=s 242 j /\z 286 j=s 234 j /\z 287 j=s 235 j.
Proof. intros J z;unfold z,remember_rows;cbn [semantics];rewrite !at_other,!at_self by lia;cbn [PRAMMatrix.cell PRAMExpressions.value];repeat rewrite at_other by lia;repeat rewrite at_self by lia;cbn [PRAMMatrix.cell PRAMExpressions.value];repeat rewrite at_other by lia;auto. Qed.
Lemma row_storable q cap n s r ps w top rows sizes:
 n=length rows->r<q->prefix (s 217) q<=cap->0<length ps<=s 224 r->length ps=s 217 r->
 s 223 r+s 224 r<=n->indices_valid rows sizes (s 223 r) (s 224 r)->body_words s r ps->
 PRAMNames.fits w (section_text rows)->memory_image w top rows sizes s->
 let z:=semantics (compare_rows q cap n++remember_rows q) s in
 let res:=classify_ranges w top rows sizes (s 223 r) (s 224 r) ps in
 z 285 r=field res 0 /\(field res 0=2->z 286 r=field res 1 /\z 287 r=field res 2).
Proof.
 intros -> R Room Live L Range Index Words Fits Image z res;
 destruct (rectangular_answer q cap w top rows sizes s r ps R Room Live L Range Index Words Fits Image) as [A B].
 destruct (rectangular_run q cap (length rows) s) as [_ [E _]];rewrite (E 242 ltac:(lia)) in A;rewrite (E 234 ltac:(lia)),(E 235 ltac:(lia)) in B.
 unfold z;rewrite semantics_cat;destruct (saved q (semantics (compare_rows q cap (length rows)) s) r R) as [F [G H]];
 rewrite F,G,H;split;[exact A|exact B].
Qed.
Theorem cache_site xs f s ec es ep el w top k src tgt bx dy:
 represents xs f->scoped_file f=true->prefix_ok xs s 55->
 let d:=PRAMDirectory.arena xs f ec es ep el w top in let rows:=PRAMDispatch.rows d in let sizes:=PRAMDispatch.ends d in
 let fs:=table xs f in let n:=length xs in let e:=scan_depth n in let h:=S (Nat.sqrt n) in let q:=row_count e h in let cap:=3*(n+1)*h in
 k<n->site_at xs k=(src,tgt)->nth_error fs src=Some (Some bx)->nth_error fs tgt=Some (Some dy)->
 PRAMNames.fits w (section_text rows)->Forall (fun c=>snd c<top) rows->memory_image w top rows sizes s->
 ClosedTarget.size (codomain bx)<=ClosedTarget.size (domain dy)->
 let z:=semantics (table_program n h cap (length rows)) s in
 exists j,selected e h s k=Some j /\j<q /\let ans:=lower (domain_start dy) (classify (codomain bx) (domain dy)) in
 z 285 j=field ans 0 /\(field ans 0=2->z 286 j=field ans 1 /\z 287 j=field ans 2).
Proof.
 intros X Scope Dir d rr sz fs n e h q cap K Site Src Tgt Fits Depth Image Match z.
 assert (IS:src<length fs) by (apply nth_error_Some;rewrite Src;discriminate).
 assert (IT:tgt<length fs) by (apply nth_error_Some;rewrite Tgt;discriminate).
 assert (J1:src<entries f) by (change (src<length fs);exact IS) || (unfold fs in IS;now rewrite table_count in IS).
 assert (J2:tgt<entries f) by (unfold fs in IT;now rewrite table_count in IT).
 pose proof (selected_pair xs f s k src tgt X Dir K Site IS IT) as Sel;
 cbv zeta in Sel;fold fs n e h q in Sel;rewrite (nth_error_nth _ _ None Src),(nth_error_nth _ _ None Tgt) in Sel;
 cbn [dom_size body_size] in Sel;rewrite (proj2 (Nat.leb_le _ _) Match) in Sel;destruct Sel as (j&Pick&J&Keys&Len).
 exists j;split;auto;split;auto;set (p:=semantics (heads n e h) s).
 destruct (heads_row n e h s j J) as [P [T [W B]]];fold p in P,T,W,B;rewrite Keys in P,T,W;cbn [fst snd] in P,T,W.
 destruct (directory_fields xs f s src bx X Dir J1 Src) as [BX _];destruct (directory_fields xs f s tgt dy X Dir J2 Tgt) as [_ [DY [DS _]]];
 rewrite BX in P;rewrite DY in T;rewrite DS in W;rewrite Len in B.
 assert (Room:prefix (p 217) q<=cap) by (apply (heads_budget xs f s h X Dir)).
 assert (Im:memory_image w top rr sz p) by (apply (image_transfer _ _ _ _ _ _ Image);intros;apply heads_input;lia).
 assert (Body:body_words p j (pattern 0 (codomain bx))) by
   (apply (pattern_placed _ _ _ _ _ _ _ Im);rewrite P;apply (body_field xs f ec es ep el w top src bx X J1 Src)).
 pose proof (directory_layout xs f ec es ep el w top X Scope dy (nth_error_In _ _ Tgt)) as Target.
 destruct Target as [(pre&post&front&back&ambient&Place&Wide&Text&Ends) Closed];fold d rr sz in Text,Ends.
 set (ps:=pattern 0 (codomain bx));assert (PS:length ps=ClosedTarget.size (codomain bx)) by apply pattern_size.
 assert (Live:0<length ps<=p 224 j) by (pose proof (MarkedCursor.tree_positive (codomain bx));lia).
 assert (Bounds:p 223 j+p 224 j<=length rr) by (rewrite T,W,<-Place,Text,!length_app,annotated_size;lia).
 assert (Index:indices_valid rr sz (p 223 j) (p 224 j)) by (rewrite T,W,<-Place,Text,Ends;apply subtree_index_valid;auto).
 destruct (row_storable q cap (length rr) p j ps w top rr sz eq_refl J Room Live ltac:(lia) Bounds Index Body Fits Im) as [Tag Addr].
 assert (Exact:classify_ranges w top rr sz (p 223 j) (p 224 j) ps=lower (domain_start dy) (classify (codomain bx) (domain dy))).
 { rewrite T,W,<-Place,Text,Ends;apply ranges_classify;auto;rewrite <-Text;auto. }
 rewrite Exact in Tag,Addr;unfold z,table_program;fold n e h q;rewrite semantics_cat;fold p;split;[exact Tag|exact Addr].
Qed.
