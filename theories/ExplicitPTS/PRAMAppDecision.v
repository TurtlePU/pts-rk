From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier
 PRAMOperands PRAMRectFirst PRAMRectMiddle PRAMRectEnd PRAMRectExact PRAMViews PRAMChecks PRAMPieces PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels
 PRAMMatrix PRAMRetain PRAMWords PRAMWordEval PRAMAtomic PRAMAtomicRun PRAMBaseData PRAMStepMark PRAMArrows PRAMMarkIndex
 PRAMWordViews PRAMSourceCode PRAMHeads PRAMDescriptors PRAMRangePort PRAMProbeLevels PRAMRectangle PRAMRectPhysical PRAMCache PRAMController
 PRAMClassifyProgram PRAMOrdinaryRows PRAMPattern PRAMApply PRAMFreshRun PRAMApplication PRAMInline PRAMOrdinaryWeak PRAMPaths.
Import ListNotations.

Lemma subst_width b:forall k a,ClosedTarget.size b<=ClosedTarget.size (substitute k a b).
Proof. induction b as [r|j|i|o u IH v J];intros k a;cbn [ClosedTarget.size substitute];try lia.
 - destruct (i?=k);cbn [ClosedTarget.size];try lia;rewrite lifted_width;apply MarkedCursor.tree_positive.
 - specialize (IH k a);specialize (J (under o k) a);lia.
Qed.
Theorem application_answer q w top rows sizes s r b arg T target:r<q->
 PRAMNames.fits w (section_text rows)->Forall (fun c=>snd c<top) rows->word_bank w (section_text rows) s->
 width_word s (s 322 r)=ClosedTarget.size b->width_word s (s 325 r)=ClosedTarget.size T->
 width_word s (s 323 r)=ClosedTarget.size arg->PRAMPaths.placed (section_text rows) (s 323 r/2) arg->
 (ClosedTarget.size b<=ClosedTarget.size T->target_region rows sizes target T /\closed 0 T /\oracle_columns s r (lower target (classify b T)))->
 let z:=semantics (apply_jobs q (length rows)) s in PRAMAtomicRun.binary (z 275 r) /\(z 275 r=1 <->substitute 0 arg b=T).
Proof.
 intros R Fit Depth Bank Body Target Arg [Bound Slice] Col z;
 assert (Len:length (section_text rows)=length rows) by (unfold section_text;apply length_map).
 destruct (Nat.leb_spec (ClosedTarget.size b) (ClosedTarget.size T)) as [Size|Big].
 - destruct (Col Size) as [(pre&post&front&back&d&Addr&Align&Cells&Ends) [Closed Source]];
   assert (Budget:fits_body s r=true) by (unfold fits_body;rewrite Body,Target;now apply Nat.leb_le).
   assert (Good:candidate_ok (length (section_text rows)) (lower target (classify b T))) by
    (rewrite Cells,Addr;apply (lower_safe w top pre post front back d T b);auto;rewrite <-Cells;auto).
   pose proof (result_app q w (section_text rows) s r _ R Fit Bank Budget Good Source) as Out;
   rewrite Len,Arg in Out;fold z in Out;rewrite Out;split;[apply binary_bool|].
   rewrite Addr;subst rows;pose proof (classified_argument w top pre post b d T front back arg (s 323 r/2) Align Fit Depth Closed Bound Slice) as E;
   rewrite (ranges_classify _ _ _ _ _ _ _ _ _ Align Fit Depth Closed) in E;
   rewrite <-E;destruct (accepts_range w (section_text (pre++annotated d T++post)) (lower (length pre) (classify b T)) (s 323 r/2) (ClosedTarget.size arg));cbn [Nat.b2n];intuition discriminate.
 - assert (Budget:fits_body s r=false) by (unfold fits_body;rewrite Body,Target;now apply Nat.leb_gt).
   unfold z;rewrite (result_oversize q (length rows) s r R Budget);split;[left;reflexivity|split;[discriminate|intro E;pose proof (subst_width b 0 arg);rewrite E in *;lia]].
Qed.
