From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RecordCodec RAMFrameLanes RAMParents RAMAncestors RAMFileLayout RAMPlacement CompactRecords
 ClosedTarget Intervals FileCosts RecordRequests RawIntervals OperandArena RAMEraseStorage
 PRAMScan PRAMProgram PRAMState PRAMRows PRAMNames PRAMTables PRAMClassifier PRAMViews PRAMOperands PRAMDispatch
 PRAMPaths PRAMTrails PRAMChecks PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMProbeLevels PRAMRangePort PRAMController
 PRAMRectExact PRAMStepMark.
Import ListNotations.
Definition last_address (s:store) p:=S (s 40 (s 2 p-1)).
Lemma equal_prefix w text a b x y:PRAMNames.fits w text->PRAMPaths.placed text a x->PRAMPaths.placed text b y->
 Nat.b2n (PRAMViews.same_range w text a b (ClosedTarget.size x))*Nat.b2n (ClosedTarget.size x=?ClosedTarget.size y)=
 Nat.b2n (literal_edge x y).
Proof.
 intros F [A X] [B Y];unfold literal_edge;destruct (Nat.eqb_spec (ClosedTarget.size x) (ClosedTarget.size y)) as [E|D].
 - rewrite Nat.mul_1_r;apply f_equal,Bool.eq_true_iff_eq;rewrite same_range_spec by (assumption||lia).
   rewrite X,E,Y;destruct (tree_eq x y);[subst;intuition|split;[intro Q;apply Intervals.prefix_inj in Q;contradiction|discriminate]].
 - rewrite Nat.mul_0_r;destruct (tree_eq x y);[subst;contradiction|reflexivity].
Qed.
Lemma endpoints_word q r w text s x y:
 r<q->PRAMNames.fits w text->word_bank w text s->
 let a:=last_address s (s 322 r) in let b:=last_address s (s 323 r) in
 PRAMPaths.placed text a x->PRAMPaths.placed text b y->s 98 a=ClosedTarget.size x->s 98 b=ClosedTarget.size y->
 semantics (endpoints q (length text)) s 278 r=Nat.b2n (literal_edge x y).
Proof.
 intros R Fit Word a b X Y SX SY;set (c:=atrow q 260 (last_term (cell 322)));set (u:=step c s);
 set (d:=atrow q 261 (last_term (cell 323)));set (v:=step d u);set (f:=atrow q 262 (load 98 (cell 260)));
 set (t:=step f v);set (k:=query q (length text) 278);set (z:=semantics k t).
 assert (A:u 260 r=a) by (unfold u,c;rewrite at_self by exact R;unfold a,last_address,last_term;cbn [lit sub add cell value calculate];lia).
 assert (B:v 261 r=b) by (unfold v,d;rewrite at_self by exact R;unfold b,last_address,last_term;cbn [lit sub add cell value calculate];unfold u,c;rewrite !at_other by lia;lia).
 assert (C:t 262 r=ClosedTarget.size x) by (unfold t,f;rewrite at_self by exact R;cbn [cell value];unfold v,d;rewrite !at_other by lia;rewrite A;unfold u,c;rewrite at_other by lia;exact SX).
 assert (Keep:forall p,p<>260->p<>261->p<>262->forall i,t p i=s p i).
 { intros p P Q G i;unfold t,v,u,f,d,c;rewrite !at_other by lia;reflexivity. }
 assert (T:word_bank w text t) by (destruct Word as [Tok Tbl];split;intros;rewrite Keep by lia;auto).
 assert (Lx:a+ClosedTarget.size x<=length text) by exact (proj1 X).
 pose proof (query_exact q 278 w text t r R Fit T ltac:(rewrite C;lia)) as K;fold k z in K.
 assert (First:t 260 r=a) by (unfold t,f,v,d;rewrite !at_other by lia;exact A).
 assert (Second:t 261 r=b) by (unfold t,f;rewrite at_other by lia;exact B).
 rewrite First,Second,C in K.
 set (final:=atrow q 278 (mul (cell 278) (eq (cell 262) (load 98 (cell 261))))).
 change (semantics (k++[final]) t 278 r=Nat.b2n (literal_edge x y)).
 rewrite semantics_cat;change (step final z 278 r=Nat.b2n (literal_edge x y));unfold final;rewrite at_self by exact R;
 cbn [mul eq cell value calculate];rewrite K;unfold z,k;rewrite !query_keep by lia;rewrite C,Second,Keep by lia;rewrite SY;
 now apply equal_prefix.
Qed.
Lemma raw_location xs t p:RAMPlacement.placed xs p (raw_node t)->raw_address xs p=p.
Proof. intro P;unfold raw_address;rewrite (known_tag _ _ _ P);destruct (kind_eq _ _);[reflexivity|exfalso;apply n, (proj1 (raw_form t))]. Qed.
Lemma raw_information xs ec es ep el w top cat s:let d:=arena_for xs ec es ep el w top cat in
 framed_region xs->memory_image w top (rows d) (PRAMDispatch.ends d) s->
 forall t p,RAMPlacement.placed xs p (raw_node t)->resident (rows d) p t /\width_index s p t.
Proof.
 intros d F Image t p P;split;[exact (proj1 (raw_layout_at xs ec es ep el w top cat F t p P))|].
 pose proof (physical_widths d w top s (raw_at p) t (raw_target xs ec es ep el w top cat p t F P) Image) as W;
 change (width_index s (raw_address xs p) t) in W;now rewrite (raw_location _ _ _ P) in W.
Qed.
Theorem physical_endpoints xs ec es ep el w top cat s:let d:=arena_for xs ec es ep el w top cat in
 framed_region xs->memory_image w top (rows d) (PRAMDispatch.ends d) s->PRAMNames.fits w (text d)->
 (forall i,s 2 i=RAMFrameLanes.ends xs i)->(forall i,i<length xs->s 40 i=parents xs i)->
 forall q r p v l u,r<q->s 322 r=p->s 323 r=v->
 RAMPlacement.placed xs p (trail_node l)->RAMPlacement.placed xs v (trail_node u)->
 semantics (endpoints q (length (text d))) s 278 r=Nat.b2n (literal_edge (PRAMPaths.endpoint (fst l) (snd l)) (PRAMPaths.endpoint (fst u) (snd u))).
Proof.
 intros d F Image Fit End Parent q r p v l u R A B X Y.
 pose proof (raw_layout_at xs ec es ep el w top cat F) as Lay;fold d in Lay.
 destruct (trail_layout xs d F Lay l p X) as [_ LP];destruct (trail_layout xs d F Lay u v Y) as [_ UP].
 assert (Adr:forall t i,RAMPlacement.placed xs i (trail_node t)->last_address s i=terminal xs i).
 { intros t i H;unfold last_address,terminal,preceding;rewrite End,Parent;[reflexivity|].
   pose proof (located_end _ _ _ H);pose proof (located_size _ _ _ H);pose proof (known_tag _ _ _ H);
   pose proof (RAMPlacement.nonempty_size (trail_node t));lia. }
 destruct (raw_information xs ec es ep el w top cat s F Image _ _ LP) as [LX LW].
 destruct (raw_information xs ec es ep el w top cat s F Image _ _ UP) as [UX UW].
 apply endpoints_word with (w:=w);try assumption;[apply Image| | | |];rewrite ?A,?B,?(Adr _ _ X),?(Adr _ _ Y);
 [apply resident_placed,LX|apply resident_placed,UX|apply width_root,LW|apply width_root,UW].
Qed.
