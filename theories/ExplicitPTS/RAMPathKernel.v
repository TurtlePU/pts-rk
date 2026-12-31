From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors
 RecordCodec FrameDriver RecordRequests PRAMFile CompactRecords CompactMachine CompactScope ClosedTarget CompactViews
 RawIntervals OperandArena FileCosts ParallelJudgments PRAMKernels PRAMMatrix PRAMController PRAMClassifier
 PRAMDispatch PRAMRectExact PRAMState PRAMNames PRAMPaths PRAMTrails PRAMStepCells RAMPathEndpoints RAMPathSteps
 RAMPathCoverage RAMPathDecision RAMPathSlots RequestLayout.
Definition source_root (mode:bool) xs:=if mode then exists c,RAMPlacement.placed xs 2 (proof_node c) else exists f,CompactRecords.represents xs f.
Definition marked_rows a r:=match r with Some (path_test p q)=>out (path_compare (paths a p) (paths a q))|_=>true end.
Definition final_rows q n z r i:=match r with Some (path_test _ _)=>live_word (semantics (endpoints q n) z 278 i)|_=>true end.
Theorem kernel_paths xs w top ec es ep el cat mode k h b sp a stepend lastend:
 let d:=arena_for xs ec es ep el w top cat in let n:=length xs in let q:=lanes mode n in
 let ts:=length (text d) in let req:=row mode xs k h b sp in
 let pass:=step_bit n n ts mode stepend in let last:=fun i=>final_rows q ts lastend (req i) i in
 framed_region xs->physical_tree xs->source_root mode xs->reads_paths xs a->PRAMNames.fits w (text d)->
 memory_image w top (rows d) (PRAMDispatch.ends d) stepend->memory_image w top (rows d) (PRAMDispatch.ends d) lastend->
 (forall i,stepend 1 i=tags xs i)->(forall i,stepend 2 i=RAMFrameLanes.ends xs i)->(forall i,stepend 3 i=args xs i)->
 (forall i,i<n->stepend 40 i=parents xs i)->(forall i,lastend 2 i=RAMFrameLanes.ends xs i)->(forall i,i<n->lastend 40 i=parents xs i)->
 (forall i p v,i<q->req i=Some (path_test p v)->lastend 322 i=p /\lastend 323 i=v)->
 ((forall i,i<q->last i=true) /\forallb pass (seq 0 n)=true <-> forall i,i<q->marked_rows a (req i)=true).
Proof.
 intros d n q ts req pass last F Tree Root Read Fit Image EndImage Tag End Arg Par EndE ParE Source.
 destruct (physical_rows xs ec es ep el w top cat stepend mode F Tree Fit Image Tag Arg Par) as [Quiet [Steps Idle]];fold n d ts pass in Quiet,Steps,Idle.
 assert (Bound:upper mode xs<=n).
 { destruct mode;[destruct Root as [c P];pose proof (located_size _ _ _ P);change (RAMFrameLanes.ends xs 2<=length xs);rewrite (located_end _ _ _ P);lia|apply Nat.le_refl]. }
 assert (Coverage:forallb pass (seq 0 n)=true <->cast_checks xs pass (lower mode) (upper mode xs)).
 { destruct mode.
   - destruct Root as [c P];apply (tree_coverage _ _ c P Quiet);intros i I Out;apply Idle;[exact I|].
     unfold window;rewrite End;destruct Out as [L|R];[rewrite (proj2 (Nat.leb_gt 2 i) L)|rewrite (proj2 (Nat.ltb_ge _ _) R),andb_false_r];reflexivity.
   - destruct Root as [f P];apply (file_coverage _ _ f P Quiet). }
 pose proof (retained_paths mode xs k h b sp pass last Tree Bound Coverage) as G;fold n q req in G;rewrite <-G.
 assert (Row:forall i,i<q->marked_rows a (req i)=last i && slot_gate xs pass (req i)).
 { intros i I;unfold last;destruct (req i) as [[p|p o fo|u v|p v|]|] eqn:R;try reflexivity.
   destruct (path_geometry mode xs k h b sp i p v stepend Tree End ltac:(intro T;subst mode;exact Root) R) as (l&u&X&Y&C&D).
   destruct (Source _ _ _ I R) as [A B];unfold marked_rows,final_rows,slot_gate.
   pose proof (physical_endpoints xs ec es ep el w top cat lastend F EndImage Fit EndE ParE q i p v l u I A B X Y) as V;fold d ts in V;rewrite V.
   rewrite (path_factors xs _ pass a p v l u F Quiet Steps Read X Y C D).
   destruct (literal_edge _ _), (path_steps xs pass p v);reflexivity. }
 split;intros All i I;[rewrite Row by exact I;apply All,I|rewrite <-(Row i I);apply All,I].
Qed.
