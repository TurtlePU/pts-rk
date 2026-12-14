From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget PairSchedule PRAMScan PRAMProgram PRAMState MachineRun PRAMNames PRAMTables
 PRAMClosed PRAMViews PRAMRows PRAMPattern PRAMClassifier PRAMClassifyProgram PRAMOperands PRAMRectFirst PRAMRectExact
 PRAMBatch PRAMDirectory PRAMDispatch PRAMMatrixFile PRAMMatrix PRAMExpressions PRAMKernels PRAMRagged
 Framing RecordRequests CompactScope CompactRecords RAMForestDirectory OperandArena RawIntervals PRAMColumns PRAMRetain
 PRAMProbeLevels PRAMRectangle PRAMRectPhysical PRAMCache PRAMFreshRun.
Import ListNotations.

Lemma remember_keeps q s d:(d<285 \/287<d)->forall i,semantics (remember_rows q) s d i=s d i.
Proof. intros P;apply (PRAMRetain.outside 285 287);auto;unfold interval,remember_rows;repeat constructor;cbn [target atrow port];lia. Qed.
Lemma table_keeps n h cap arena s d:(d<211 \/242<d<284 \/287<d)->forall i,
 semantics (table_program n h cap arena) s d i=s d i.
Proof. intros P i;unfold table_program;rewrite !semantics_cat,remember_keeps,rect_keeps,heads_input by lia;reflexivity. Qed.
Lemma saved_selector n h cap arena s k:k<n->s 54 k<=stride (scan_depth n)->
 semantics (table_program n h cap arena) s 284 k=
 match selected (scan_depth n) h s k with Some j=>S j|None=>0 end.
Proof. intros K Bound;unfold table_program,heads;rewrite !semantics_cat,remember_keeps,rect_keeps,args_immutable by lia;
 cbn [semantics];rewrite at_self by auto;apply selection_execute,Bound. Qed.

Theorem cached_reply xs f s ec es ep el w top k src tgt bx dy:
 represents xs f->scoped_file f=true->prefix_ok xs s 55->
 let d:=PRAMDirectory.arena xs f ec es ep el w top in let rows:=PRAMDispatch.rows d in let sizes:=PRAMDispatch.ends d in
 let fs:=table xs f in let n:=length xs in let e:=scan_depth n in let h:=S (Nat.sqrt n) in let cap:=3*(n+1)*h in
 k<n->site_at xs k=(src,tgt)->nth_error fs src=Some (Some bx)->nth_error fs tgt=Some (Some dy)->
 PRAMNames.fits w (section_text rows)->Forall (fun c=>snd c<top) rows->memory_image w top rows sizes s->
 ClosedTarget.size (codomain bx)<=ClosedTarget.size (domain dy)->
 let z:=semantics (table_program n h cap (length rows)) s in let hit:=z 284 k in
 let ans:=lower (domain_start dy) (classify (codomain bx) (domain dy)) in
 hit<>0 /\z 285 (hit-1)=field ans 0 /\(field ans 0=2->z 286 (hit-1)=field ans 1 /\z 287 (hit-1)=field ans 2).
Proof.
 intros X Scope Dir d rr sz fs n e h cap K Site Src Tgt Fit Depth Image Size z hit ans;
 destruct (cache_site xs f s ec es ep el w top k src tgt bx dy X Scope Dir K Site Src Tgt Fit Depth Image Size)
 as (j&Pick&J&Tag&Fields);fold n e h cap in Pick,J,Tag,Fields;fold d rr z ans in Tag,Fields.
 destruct (physical_columns xs f s X Dir) as [_ [Count [_ Sites]]];specialize (Sites k K);rewrite Site in Sites;injection Sites as A B.
 assert (T:tgt<length fs) by (apply nth_error_Some;rewrite Tgt;discriminate).
 pose proof (power_band n) as [Box _];fold e in Box;fold n fs in Count.
 assert (Bank:s 54 k<=stride e) by (rewrite B;lia).
 assert (H:hit=S j) by (unfold hit,z;rewrite (saved_selector n h cap (length rr) s k K Bank);fold e;now rewrite Pick).
 rewrite H,Nat.sub_succ,Nat.sub_0_r;repeat split;auto;lia.
Qed.
