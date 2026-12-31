From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier
 PRAMInline PRAMInlineProgram PRAMOperands PRAMRectFirst PRAMRectExact PRAMViews PRAMChecks PRAMRagged PRAMPieces PRAMPattern PRAMRows
 PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMRetain PRAMOpenOwners PRAMOpenEmit PRAMOpenResult
 PRAMPackedOpen PRAMWords PRAMWordEval PRAMOrdinary PRAMDescriptors PRAMProbeLevels PRAMOrdinaryRows PRAMOrdinaryBeta PRAMDispatch PRAMExpand.
Import ListNotations.

Lemma weak_shape q cap s r t x:r<q->s 320 r=3->s 321 r=3->prefix (width_at s) q<=cap->
 natural_formula s (s 324 r) (s 325 r) (s 326 r) t->natural_base s (s 322 r) x->
 let z:=semantics (setup_open q cap) s in let a:=prefix (width_at s) r in let n:=ClosedTarget.size t in
 before (z 218) r=a /\z 218 r=a+n /\a+n<=cap /\z 217 r=n /\z 233 r=1 /\z 235 r=ClosedTarget.size x /\
 forall j,j<n->z 220 (a+j)=r /\z 221 (a+j)=j /\z 228 (a+j)=0 /\z 230 (a+j)=token_word (nth j (Intervals.prefix t) (rank_token 0)).
Proof.
 intros R Kind Weak Room [Width Tar] [SX _] z a n;set (u:=semantics (prepare_rows q) s);set (p:=semantics (packing q cap) u);set (v:=semantics (pieces cap) p);
 assert (Z:z=semantics (prepare_slots cap) v) by (unfold z,setup_open,packed;now rewrite !semantics_cat).
 assert (U:forall d,d<217\/235<d->forall j,u d j=s d j) by (intros;apply rows_inputs;assumption).
 assert (Prefix:forall j,j<=q->prefix (u 217) j=prefix (width_at s) j) by (intros;apply prefix_agrees;intros;apply widths_fetched;lia).
 assert (Wide:u 217 r=n) by (unfold u;rewrite widths_fetched by auto;unfold width_at;rewrite Kind,Weak;exact Width).
 assert (Cut:a+n<=cap) by (pose proof (PRAMScan.prefix_mono (u 217) (S r) q ltac:(lia));rewrite (Prefix q (Nat.le_refl q)) in H;cbn [prefix] in H;rewrite (Prefix r (Nat.lt_le_incl _ _ R)),Wide in H;unfold a;lia).
 destruct (pack_store q cap u) as [Ends [_ Unmoved]];fold p in Ends,Unmoved;
 assert (V:forall d,d<225\/228<d->forall j,v d j=p d j) by (intros;apply (PRAMRetain.outside _ _ _ d (pieces_interval cap));auto).
 assert (H:forall d,d<217\/235<d->forall j,v d j=s d j) by (intros;rewrite V,Unmoved,U by lia;reflexivity).
 assert (Old:forall d,d<225\/230<d->forall j,z d j=p d j) by (intros d D j;rewrite Z,slots_kept,V by lia;reflexivity).
 assert (Start:before (z 218) r=a) by (destruct r;[reflexivity|cbn [before];rewrite Old,Ends,Prefix by lia;reflexivity]).
 assert (End:z 218 r=a+n) by (rewrite Old,Ends by lia;cbn [prefix];rewrite Prefix,Wide by lia;reflexivity).
 destruct (row_params q s r R) as [_ [Body [_ Arg]]];fold u in Body,Arg;rewrite Weak in Body,Arg;cbn [Nat.eqb] in Body,Arg;
 split;[exact Start|];split;[exact End|];split;[exact Cut|];split;[rewrite Old,Unmoved by lia;exact Wide|];split;[rewrite Old,Unmoved by lia;exact Body|];
 split;[rewrite Old,Unmoved,Arg,SX by lia;reflexivity|].
 intros j J;destruct (pack_at q cap u r j R ltac:(lia) ltac:(rewrite Prefix by lia;exact Room)) as [I [O F]];
 rewrite (Prefix r (Nat.lt_le_incl _ _ R)) in I,O,F;fold p a in I,O,F;
 assert (Owner:v 220 (a+j)=r) by (rewrite V by lia;exact O);assert (Off:v 221 (a+j)=j) by (rewrite V by lia;exact F);
 destruct (slots_read cap v (a+j) r j I Owner Off) as [Zero [_ Word]];
 rewrite (Old 220),(Old 221),O,F,Z,Zero,Word,!H,Weak by lia;rewrite (fword_kept s v _ _ _ j ltac:(intro;apply H;lia) ltac:(intro;apply H;lia)),Tar by auto;auto.
Qed.
Lemma weak_emit cap s i r j t k:i<cap->s 220 i=r->s 221 i=j->s 321 r=3->s 323 r=k->natural_base s (s 322 r) t->
 j<ClosedTarget.size t->semantics (after_emit cap) s 247 i=token_word (nth j (Intervals.prefix (lift k 0 t)) (rank_token 0)).
Proof.
 intros I O F Weak K [_ Bits] J;set (u:=step (atrow cap 250 (choose weak_at (bword (load 322 (cell 220)) (cell 221)) (lit 0))) s);
 set (p:=step (atrow cap 251 (choose weak_at (bdepth (load 322 (cell 220)) (cell 221)) (lit 0))) u);
 assert (Old:forall d,d<>250->d<>251->forall l,p d l=s d l) by (intros;unfold p,u;rewrite !at_other by lia;reflexivity).
 assert (Read:u 250 i=read_word s (s 322 r) j) by (unfold u;rewrite at_self by lia;rewrite choose_value;cbn [value weak_at eq cell lit calculate];rewrite O,Weak;change (value s i (bword (load 322 (cell 220)) (cell 221))=read_word s (s 322 r) j);rewrite evaluate_word;cbn [value cell];now rewrite O,F).
 assert (Dep:p 251 i=read_depth s (s 322 r) j) by (unfold p;rewrite at_self by lia;rewrite choose_value;cbn [value weak_at eq cell lit calculate];unfold u at 1 2;rewrite !at_other,O,Weak by lia;change (value u i (bdepth (load 322 (cell 220)) (cell 221))=read_depth s (s 322 r) j);rewrite evaluate_depth;cbn [value cell];unfold u;rewrite !at_other,O,F by lia;apply relative_kept;intros;apply at_other;lia).
 destruct (Bits j J) as [Word Depth];set (x:=nth j (annotate 0 t) default_cell) in *;
 assert (Original:nth j (Intervals.prefix t) (rank_token 0)=fst x) by (unfold x;rewrite annotations,<- (erase_annotations t 0);apply map_read;rewrite annotated_size;exact J).
 assert (Lifted:nth j (Intervals.prefix (lift k 0 t)) (rank_token 0)=lifted k x) by (unfold x;rewrite <-lifted_prefix;apply map_read;rewrite annotations,annotated_size;exact J).
 unfold after_emit;cbn [semantics];fold u p;rewrite at_self by lia;rewrite choose_value;cbn [weak_at eq cell lit value calculate];rewrite Old,Old,O,Weak by lia;
 rewrite Lifted;destruct x as [tok depth];apply lifted_value;cbn [value cell];[unfold p;rewrite at_other,Read,Word,Original by lia;reflexivity|rewrite Dep;exact Depth|now rewrite !Old,O,K by lia].
Qed.
Lemma lifted_width x:forall k h,ClosedTarget.size (lift k h x)=ClosedTarget.size x.
Proof. induction x;intros;simpl;try rewrite IHx1,IHx2;auto. Qed.
Lemma natural_kept s p x t:natural_base s x t->(forall d,d=96\/d=97\/d=98->forall j,p d j=s d j)->natural_base p x t.
Proof. intros [Sz W] Old;split;[rewrite (width_kept s p) by (intro;apply Old;auto);exact Sz|];
 intros j J;rewrite (word_kept s p),(relative_kept s p) by (intro;apply Old;auto);apply W,J. Qed.
Lemma one_weight n w:0<n->prefix (fun j=>if j=?0 then w else 0) n=w.
Proof. destruct n as [|n];[lia|intros _];induction n;[reflexivity|]. change (prefix (fun j=>if j=?0 then w else 0) (S n)+0=w);lia. Qed.
Local Opaque PRAMKernels.semantics PRAMKernels.step.
Theorem ordinary_weak q cap s r x t:r<q->s 320 r=3->s 321 r=3->prefix (width_at s) q<=cap->
 natural_formula s (s 324 r) (s 325 r) (s 326 r) t->natural_base s (s 322 r) x->
 let out:=semantics (ordinary q cap) s 276 r in (out=0\/out=1) /\(out=1<->lift (s 323 r) 0 x=t).
Proof.
 intros R Kind Weak Room Tar Src out;set (p:=semantics (setup_open q cap) s);set (u:=semantics (owner_steps cap++emission cap) p);
 set (v:=semantics (after_emit cap) u);set (a:=prefix (width_at s) r);set (n:=ClosedTarget.size t);
 destruct (weak_shape q cap s r t x R Kind Weak Room Tar Src) as [Start [End [Cut [Wid [B [Arg Slot]]]]]];fold p a n in Start,End,Cut,Wid,B,Arg,Slot.
 assert (U:forall d,d<239\/247<d->forall j,u d j=p d j) by (intros;unfold u;apply emitted_keep;assumption).
 assert (Orig:forall d,d<217\/247<d->forall j,u d j=s d j) by (intros;rewrite U by lia;unfold p;apply open_setup_keeps;lia).
 assert (V:forall d,d<>247->d<>250->d<>251->forall j,v d j=u d j) by (intros;unfold v;apply after_keep;lia).
 assert (K:forall d,d<239->forall j,v d j=p d j) by (intros;rewrite V,U by lia;reflexivity).
 assert (Pre:before (v 218) r=a) by (destruct r;[reflexivity|cbn [before] in *;rewrite K by lia;exact Start]).
 assert (All:out=semantics (result q cap) v 249 r) by (unfold out;rewrite ordinary_setup,!semantics_cat;cbn [semantics];rewrite at_self by lia;cbn [value cell];unfold v,u;now rewrite semantics_cat).
 assert (Real:0<n) by exact (MarkedCursor.tree_positive t).
 pose proof (result_value q cap v r R) as E. cbv zeta in E.
 rewrite Pre,(K 217 ltac:(lia)),(K 218 ltac:(lia)),Wid in E.
 specialize (E End Cut).
 assert (Fits:(v 233 r<=?n)=true) by (apply Nat.leb_le;rewrite (K 233 ltac:(lia)),B;exact Real).
 rewrite Fits in E.
 assert (Sum:forall j,v 239 j=scanned cap (widths p) j).
 { intro j;rewrite V by lia;unfold u;rewrite semantics_cat,emission_keep by lia;apply (proj1 (open_owner_state cap p)). }
 assert (Price:before (v 239) (a+n)-before (v 239) a=ClosedTarget.size x).
 { rewrite (before_equal (v 239) (scanned cap (widths p)) (a+n)),(before_equal (v 239) (scanned cap (widths p)) a) by (intros;apply Sum);
   rewrite chunk_end by exact Cut;unfold chunk;rewrite <-(one_weight n (ClosedTarget.size x) Real);apply prefix_agrees;
   intros j J;destruct (Slot j J) as [O [F [Zero _]]];unfold widths,expand_width;rewrite O,F,B,Zero,Arg;destruct j;reflexivity. }
 rewrite Price in E;set (good:=fun j=>v 247 (a+j)=?v 230 (a+j));fold good in E;cbn [andb] in E;
 rewrite All,E;split;[destruct (_&&_);auto|].
 assert (Source:natural_base u (u 322 r) x) by (rewrite Orig by lia;apply (natural_kept s);[exact Src|intros;apply Orig;lia]).
 assert (Compare:forall j,j<n->j<ClosedTarget.size x->(good j=true<->
 nth j (Intervals.prefix (lift (s 323 r) 0 x)) (rank_token 0)=nth j (Intervals.prefix t) (rank_token 0))).
 { intros j J X. destruct (Slot j J) as [Row [Offset [_ Expected]]].
   assert (O:u 220 (a+j)=r) by (rewrite (U 220 ltac:(lia));exact Row).
   assert (Id:u 221 (a+j)=j) by (rewrite (U 221 ltac:(lia));exact Offset).
   assert (KindU:u 321 r=3) by (rewrite (Orig 321 ltac:(lia));exact Weak).
   pose proof (weak_emit cap u (a+j) r j x (s 323 r) ltac:(lia) O Id KindU (Orig 323 ltac:(lia) r) Source X) as Emitted.
   fold v in Emitted. unfold good;rewrite Nat.eqb_eq,Emitted,(K 230 ltac:(lia)),Expected.
   split;[apply token_word_inj|now intros ->]. }
 assert (One:forall b,Nat.b2n b=1<->b=true) by (intros [];intuition discriminate).
 rewrite One,andb_true_iff,Nat.eqb_eq,all_bits;split.
 - intros [Size Bits];apply prefix_inj;apply nth_ext with (d:=rank_token 0) (d':=rank_token 0);[rewrite !prefix_length,lifted_width;exact Size|];
   intros j J;rewrite prefix_length,lifted_width in J;apply (proj1 (Compare j ltac:(lia) J));apply Bits;lia.
 - intro X;assert (Size:ClosedTarget.size x=n) by (unfold n;rewrite <-X,lifted_width;reflexivity);split;[exact Size|];
   intros j J;apply (proj2 (Compare j J ltac:(lia)));now rewrite X.
Qed.
