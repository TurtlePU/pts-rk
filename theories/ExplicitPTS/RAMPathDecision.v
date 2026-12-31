From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors
 RecordCodec FrameDriver RecordRequests RecordContents RecordDecision PRAMFile CompactRecords CompactMachine CompactScope ClosedTarget CompactViews
 RawIntervals OperandArena FileCosts ParallelJudgments PRAMKernels PRAMMatrix PRAMController PRAMClassifier
 PRAMDispatch PRAMRectExact PRAMState PRAMNames PRAMPaths PRAMTrails PRAMStepCells RAMPathEndpoints RAMPathSteps RAMPathCoverage.
Import ListNotations.
Definition path_steps xs pass p v:=forallb pass (seq p (span_at xs p)) &&forallb pass (seq v (span_at xs v)).
Lemma path_factors xs enabled pass a p v l u:
 framed_region xs->quiet_rows xs pass->step_rows xs enabled pass->reads_paths xs a->
 RAMPlacement.placed xs p (trail_node l)->RAMPlacement.placed xs v (trail_node u)->
 covered enabled p (CompactRecords.nodes (trail_node l))->covered enabled v (CompactRecords.nodes (trail_node u))->
 out (path_compare (paths a p) (paths a v))=
 path_steps xs pass p v &&literal_edge (PRAMPaths.endpoint (fst l) (snd l)) (PRAMPaths.endpoint (fst u) (snd u)).
Proof.
 intros F Q S Read X Y C U;rewrite (Read _ _ X),(Read _ _ Y),(paths_bit l u 0 0);unfold path_bits,path_steps.
 rewrite forallb_app,(trail_rows _ _ _ F Q S _ _ X C),(trail_rows _ _ _ F Q S _ _ Y U);reflexivity.
Qed.
Theorem path_row_verified xs ec es ep el w top cat s mode:let d:=arena_for xs ec es ep el w top cat in
 framed_region xs->physical_tree xs->PRAMNames.fits w (text d)->memory_image w top (rows d) (PRAMDispatch.ends d) s->
 (forall i,s 1 i=tags xs i)->(forall i,s 2 i=RAMFrameLanes.ends xs i)->(forall i,s 3 i=args xs i)->
 (forall i,i<length xs->s 40 i=parents xs i)->
 let n:=length xs in let pass:=step_bit n n (length (text d)) mode s in
 forall q r p v l u,r<q->s 322 r=p->s 323 r=v->
 RAMPlacement.placed xs p (trail_node l)->RAMPlacement.placed xs v (trail_node u)->
 covered (window mode s) p (CompactRecords.nodes (trail_node l))->covered (window mode s) v (CompactRecords.nodes (trail_node u))->
 (path_steps xs pass p v &&(semantics (endpoints q (length (text d))) s 278 r=?1))=out (path_compare l u).
Proof.
 intros d F Tree Fit Image Tag End Arg Parent n pass q r p v l u R A B X Y C U.
 destruct (physical_rows xs ec es ep el w top cat s mode F Tree Fit Image Tag Arg Parent) as [Quiet [Steps Idle]];fold n d pass in Quiet,Steps.
 unfold path_steps;rewrite (trail_rows _ _ _ F Quiet Steps _ _ X C),(trail_rows _ _ _ F Quiet Steps _ _ Y U).
 pose proof (physical_endpoints xs ec es ep el w top cat s F Image Fit End Parent q r p v l u R A B X Y) as V;fold d in V;rewrite V.
 rewrite (paths_bit l u 0 0);unfold path_bits;rewrite forallb_app;destruct (literal_edge _ _);reflexivity.
Qed.
