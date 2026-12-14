From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RecordCodec FrameDriver
 CompactRecords ClosedTarget FileCosts MarkedCursor RecordRequests RawIntervals OperandArena PRAMRectExact
 PRAMScan PRAMProgram PRAMState PRAMKernels PRAMMatrix PRAMClassifier PRAMNames PRAMMarks PRAMPaths PRAMTrails PRAMDispatch
 PRAMStepCells PRAMStepPlan PRAMStepOpen PRAMStepMark PRAMStepBudget RAMPathEndpoints.
Import ListNotations.
Definition window mode (s:store) i:=if mode:bool then (2<=?i)&&(i<?s 2 2) else true.
Definition live_word x:=negb (x=?0).
Definition step_bit q cap n mode s i:=live_word (semantics (checked_steps q cap n mode) s 277 i).
Definition quiet_rows xs pass:=forall i,i<length xs->tags xs i<>opcode_step->pass i=true.
Definition step_rows xs enabled pass:=forall p k x y,
 tag_at xs p=Some (Framing.step k)->RAMPlacement.placed xs (preceding xs p) (raw_node x)->RAMPlacement.placed xs (S p) (raw_node y)->
 enabled p=true->pass p=PRAMMarks.check_mark x k y.
Lemma physical_rows xs ec es ep el w top cat s mode:let d:=arena_for xs ec es ep el w top cat in
 framed_region xs->physical_tree xs->PRAMNames.fits w (text d)->memory_image w top (rows d) (PRAMDispatch.ends d) s->
 (forall i,s 1 i=tags xs i)->(forall i,s 3 i=args xs i)->(forall i,i<length xs->s 40 i=parents xs i)->
 let n:=length xs in let pass:=step_bit n n (length (text d)) mode s in
 quiet_rows xs pass /\ step_rows xs (window mode s) pass /\forall p,p<n->window mode s p=false->pass p=true.
Proof.
 intros d F Tree Fit Image Tag Arg Par n pass.
 assert (Cap:prefix (width_for mode s) n<=n).
 { apply (step_capacity _ _ _ Tree Tag);intros p t P;apply width_root;exact (proj2 (raw_information xs ec es ep el w top cat s F Image t p P)). }
 assert (Idle:forall p,p<n->select_step mode s p=false->pass p=true).
 { intros p P Z;unfold pass,step_bit;rewrite step_flag by exact P;now rewrite Z. }
 split;[intros i I Non;apply Idle;[exact I|unfold select_step;rewrite Tag,(proj2 (Nat.eqb_neq _ _) Non);reflexivity]|].
 split;[|intros p P W;apply Idle;[assumption|change ((s 1 p=?opcode_step)&&window mode s p=false);rewrite W;apply andb_false_r]].
 intros p k x y T X Y Active.
 assert (In:p<n) by (pose proof (located_size _ _ _ Y);lia).
 assert (Vars:s 3 p=k /\s 1 p=opcode_step).
 { rewrite Arg,Tag;unfold args,tags,tag_at in *;destruct (nth_error xs p) as [[[t|] stop]|];try discriminate;inversion T;auto. }
 destruct Vars as [Mark Op]. assert (On:select_step mode s p=true) by (change ((s 1 p=?opcode_step)&&window mode s p=true);rewrite Op,Nat.eqb_refl,Active;reflexivity).
 pose proof (Par p In) as Parent.
 destruct (raw_information xs ec es ep el w top cat s F Image _ _ X) as [RX WX].
 destruct (raw_information xs ec es ep el w top cat s F Image _ _ Y) as [RY WY].
 assert (Prev:previous (information mode s p)=preceding xs p) by (unfold preceding;cbn [information previous Nat.add];now rewrite Parent).
 assert (Next:following (information mode s p)=S p) by reflexivity.
 pose proof (step_verified n n w (rows d) (PRAMDispatch.ends d) top s mode p x y In Fit Image On Cap) as E.
 cbn zeta in E;rewrite Prev,Next in E;specialize (E RX RY WX WY).
 change (live_word (semantics (checked_steps n n (length (section_text (rows d))) mode) s 277 p)=PRAMMarks.check_mark x k y);rewrite E;cbn [information offset];rewrite Mark;now destruct (PRAMMarks.check_mark x k y).
Qed.
Definition covered enabled p n:=forall i,p<=i<p+n->enabled i=true.
Lemma raw_rows xs pass:quiet_rows xs pass->forall p t,RAMPlacement.placed xs p (raw_node t)->
 forallb pass (seq p (ClosedTarget.size t))=true.
Proof.
 intros Quiet p t P;apply forallb_forall;intros i I;apply in_seq in I;pose proof (located_size _ _ _ P) as B;rewrite raw_length in B;
 apply Quiet;[lia|replace i with (p+(i-p)) by lia;apply (raw_quiet _ _ _ P);lia].
Qed.
Lemma known_op xs i t:tag_at xs i=Some t->tags xs i=opcode t.
Proof. unfold tag_at,tags;destruct (nth_error xs i) as [[[u|] e]|];intros H;inversion H;reflexivity. Qed.
Lemma arrow_rows xs enabled pass:
 framed_region xs->quiet_rows xs pass->step_rows xs enabled pass->
 forall ys p i x,RAMPlacement.placed xs p (arrows_node ys)->preceding xs p=i->
 RAMPlacement.placed xs i (raw_node x)->covered enabled p (CompactRecords.nodes (arrows_node ys))->
 forall start,forallb pass (seq p (CompactRecords.nodes (arrows_node ys)))=forallb accepts_arrow (edges x start ys).
Proof.
 intros F Quiet Steps ys;induction ys as [|[k t] ys IH];intros p i x P Prev X Cover start;pose proof (known_tag _ _ _ P) as Tag;
 pose proof (located_size _ _ _ P) as B.
 - cbn [arrows_node CompactRecords.nodes seq edges forallb];rewrite Quiet;[reflexivity|cbn [arrows_node CompactRecords.nodes] in B;lia|rewrite (known_op _ _ _ Tag);discriminate].
 - destruct (children_placed _ _ _ P) as [Y [Tail _]];rewrite raw_length in Tail.
   pose proof (step_parent xs p (Framing.step k) (raw_node t) (arrows_node ys) F (proj2 (arrows_form ((k,t)::ys))) P) as Parent;rewrite raw_length in Parent.
   cbn [arrows_node CompactRecords.nodes] in Cover|-*;rewrite raw_length in Cover|-*.
   assert (Head:pass p=PRAMMarks.check_mark x k t).
   { apply (Steps p k x t Tag);[now rewrite Prev|exact Y|apply Cover;lia]. }
   assert (C:covered enabled (S p+ClosedTarget.size t) (CompactRecords.nodes (arrows_node ys))) by (intros j J;apply Cover;lia).
   cbn [seq edges forallb];rewrite seq_app,forallb_app,(raw_rows _ _ Quiet _ _ Y),Head.
   rewrite (IH _ (S p) t Tail ltac:(unfold preceding;now rewrite Parent) Y C (start+ClosedTarget.size x));reflexivity.
Qed.
Lemma trail_rows xs enabled pass:framed_region xs->quiet_rows xs pass->step_rows xs enabled pass->
 forall l p,RAMPlacement.placed xs p (trail_node l)->covered enabled p (CompactRecords.nodes (trail_node l))->
 forallb pass (seq p (span_at xs p))=forallb accepts_arrow (edges (fst l) 0 (snd l)).
Proof.
 intros F Quiet Steps [x ys] p P Cov;destruct (children_placed _ _ _ P) as [X [A _]];cbn [fst snd] in *;rewrite raw_length in A.
 pose proof (step_parent xs p Framing.path (raw_node x) (arrows_node ys) F (proj2 (trail_form (x,ys))) P) as Par;rewrite raw_length in Par.
 pose proof (located_end _ _ _ P) as E;pose proof (located_size _ _ _ P) as B;cbn [trail_node fst snd CompactRecords.nodes] in E,B,Cov;rewrite raw_length in E,B,Cov.
 unfold span_at;rewrite E;replace (p+S(ClosedTarget.size x+CompactRecords.nodes (arrows_node ys))-p) with (S(ClosedTarget.size x+CompactRecords.nodes (arrows_node ys))) by lia.
 cbn [seq forallb];rewrite Quiet by (try lia;rewrite (known_op _ _ _ (known_tag _ _ _ P));discriminate).
 rewrite seq_app,forallb_app,(raw_rows _ _ Quiet _ _ X);cbn [andb].
 apply (arrow_rows _ _ _ F Quiet Steps ys _ (S p) x A ltac:(unfold preceding;now rewrite Par) X);intros j J;apply Cov;lia.
Qed.
