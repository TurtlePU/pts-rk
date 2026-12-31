From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Framing CompactScope CompactRecords PairSchedule
 PRAMClosed PRAMNames PRAMTables PRAMClassifier PRAMApply PRAMPattern PRAMRows PRAMBatch PRAMDispatch PRAMDirectory PRAMMatrixFile
 PRAMOperands PRAMRectFirst PRAMRectExact PRAMViews PRAMChecks PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix
 PRAMWords PRAMWordEval PRAMAtomic PRAMAtomicRun PRAMBaseData PRAMSourceCode PRAMOrdinaryRows PRAMRectangle PRAMCache PRAMFreshRun
 PRAMApplication PRAMAppDecision PRAMCacheReads PRAMController PRAMProbeLevels PRAMPaths RAMForestDirectory.
From PTSrk.ExplicitPTS Require Import PRAMAppRows.
From PTSrk.ExplicitPTS.research Require Import RadixComparison.
Import ListNotations.

(** Use exactly the scope, directory, width and row premises of the
    production compact checker. Its catalog invariant supplies closedness. *)
Theorem cached_row_agreement xs f s ec es ep el w top q ext r k src tgt bx dy arg:
 represents xs f->scoped_file f=true->prefix_ok xs s 55->
 let d:=PRAMDirectory.arena xs f ec es ep el w top in let rows:=PRAMDispatch.rows d in let sizes:=PRAMDispatch.ends d in
 let n:=length xs in let h:=S (Nat.sqrt n) in let table:=semantics (table_program n h (3*(n+1)*h) (length rows)) s in
 let z:=classified_rows q ext (length rows) table in r<q->s 320 r=5->s 327 r=k->k<n->site_at xs k=(src,tgt)->
 nth_error (catalog_rows d) src=Some (Some bx)->nth_error (catalog_rows d) tgt=Some (Some dy)->
 PRAMNames.fits w (section_text rows)->Forall (fun c=>snd c<top) rows->memory_image w top rows sizes s->
 width_word s (s 322 r)=ClosedTarget.size (codomain bx)->width_word s (s 325 r)=ClosedTarget.size (domain dy)->
 width_word s (s 323 r)=ClosedTarget.size arg->PRAMPaths.placed (section_text rows) (s 323 r/2) arg->
 let result:=semantics (apply_jobs q (length rows)) z 275 r in result=Nat.b2n (indexed_argument (codomain bx) (domain dy) arg).
Proof.
  intros X Scope Dir d rr sz n h m z R Op Owner K Site Src Tgt Fit Depth IM Body Target Arg Pl result.
  destruct (cached_application xs f s ec es ep el w top q ext r k src tgt bx dy arg
    X Scope Dir R Op Owner K Site Src Tgt Fit Depth IM Body Target Arg Pl) as [Bit Correct].
  fold d rr sz n h m z result in Bit,Correct.
  destruct (directory_layout xs f ec es ep el w top X Scope dy (nth_error_In _ _ Tgt)) as [_ Closed].
  pose proof (@indexed_argument_exact (codomain bx) (domain dy) arg Closed) as E.
  destruct (indexed_argument (codomain bx) (domain dy) arg); cbn [Nat.b2n]; unfold PRAMAtomicRun.binary in Bit; intuition congruence.
Qed.
Print Assumptions cached_row_agreement.
