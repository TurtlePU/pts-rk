From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier CompactViews RecordRequests ParallelJudgments
 PRAMOperands PRAMRectExact PRAMViews PRAMChecks PRAMPieces PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels
 PRAMMatrix PRAMRetain PRAMWords PRAMWordEval PRAMAtomic PRAMAtomicRun PRAMBaseData PRAMStepMark PRAMArrows PRAMMarkIndex
 PRAMWordViews PRAMSourceCode PRAMHeads PRAMDescriptors PRAMRangePort PRAMProbeLevels PRAMFormParts PRAMOrdinaryRows PRAMSimplePlan PRAMSimpleRun PRAMSimpleExact.
Import ListNotations.

Definition underlying a ranks v:=match v with missing=>None|RecordRequests.literal f=>Some (RecordRequests.value a f)
 |weakened _ x|applied x _=>Some (RecordRequests.fetch a x)|component_rank p=>option_map rank (ranks p) end.
Lemma normalized_source w top rows sizes s r addr a ranks v:memory_image w top rows sizes s->
 (forall b,source_base rows s (encode addr b) (RecordRequests.fetch a b))->source_code addr s r v->
 (forall p,v=component_rank p->s 207 p=encoded (ranks p))->
 match underlying a ranks v with None=>available s r=false|Some t=>available s r=true /\shape_repr rows s (source_virtual s r) (primary s r) (s 323 r) t end.
Proof.
 intros IM Base S Rank;pose proof (rank_code w top rows sizes s r addr a ranks v IM Base S Rank) as Head;change (head_value s r=encoded (demand_rank (contents a ranks v))) in Head;
 destruct v as [|[x|x y]|k x|x y|p];cbn [source_code] in S;cbn [underlying RecordRequests.value];unfold available,source_virtual,primary;
 repeat match type of S with _ /\ _=>destruct S as [? S] end;
 repeat match goal with H:s 321 r=_ |- _=>rewrite H end;
 cbn [Nat.eqb negb orb andb shape_repr];try rewrite S;try solve [auto|split;[exact eq_refl|apply Base]|split;[reflexivity|exists (RecordRequests.fetch a x),(RecordRequests.fetch a y);auto]].
 - split;[reflexivity|match goal with H:s 322 r=_ |- _=>rewrite H end;exists (fetch a x),(fetch a y);auto].
 - split;[reflexivity|match goal with H:s 322 r=_ |- _=>rewrite H end;apply Base].
 - split;[reflexivity|match goal with H:s 322 r=_ |- _=>rewrite H end;apply Base].
 - cbn [contents] in Head;unfold rank_view in Head;destruct (ranks p) as [k|];cbn [option_map demand_rank head_rank is_rank encoded] in *;rewrite Head;
   [split;[reflexivity|rewrite Nat.sub_succ,Nat.sub_0_r;left;exists k;auto]|reflexivity].
Qed.
Lemma normalized_target rows s r addr a t:(forall b,source_base rows s (encode addr b) (RecordRequests.fetch a b))->target_code addr s r t->
 shape_repr rows s (target_virtual s r) (s 325 r) (s 326 r) (RecordRequests.value a t).
Proof. intros Base;destruct t as [x|x y];cbn [target_code];intros [Q P];unfold target_virtual;rewrite Q;cbn [shape_repr Nat.eqb negb RecordRequests.value];
 [rewrite P;apply Base|destruct P as [X Y];rewrite X,Y;exists (RecordRequests.fetch a x),(RecordRequests.fetch a y);auto]. Qed.
Lemma target_natural w high rows sizes s r addr a t:memory_image w high rows sizes s->
 (forall b,source_base rows s (encode addr b) (RecordRequests.fetch a b))->target_code addr s r t->
 natural_formula s (s 324 r) (s 325 r) (s 326 r) (RecordRequests.value a t).
Proof. intros IM Base;assert (Read:forall b,natural_base s (encode addr b) (RecordRequests.fetch a b)) by (intros;eapply source_natural;eauto).
 destruct t as [x|x y];cbn [target_code];intros [Q P];rewrite Q;
 [rewrite P;destruct (Read x) as [Size Words];split;[exact Size|intros j J;exact (proj1 (Words _ J))]|destruct P as [X Y];rewrite X,Y;apply (natural_extent s 1 _ _ _ _ (Read x) (Read y))]. Qed.
Theorem decoded_simple q w top rows sizes s r addr a ranks v t:r<q->0<length rows->fits w (section_text rows)->memory_image w top rows sizes s->
 (forall b,source_base rows s (encode addr b) (RecordRequests.fetch a b))->source_code addr s r v->target_code addr s r t->(forall p,v=component_rank p->s 207 p=encoded (ranks p))->
 let z:=semantics (simple_requests q (length rows)) s in z 274 r=encoded (demand_rank (contents a ranks v)) /\binary (z 273 r) /\
 (z 273 r=1<->underlying a ranks v=Some (RecordRequests.value a t)).
Proof.
 intros R N F IM Base S T Rank z;set (text:=section_text rows) in *;assert (Len:length text=length rows) by (unfold text,section_text;apply length_map);
 destruct (simple_reads q w text s r R ltac:(lia) F (proj1 IM)) as [Head _];rewrite Len in Head;fold z in Head;split;
 [rewrite Head;exact (rank_code _ _ _ _ _ _ _ _ _ _ IM Base S Rank)|];
 pose proof (normalized_source w top rows sizes s r addr a ranks v IM Base S Rank) as Dec;
 destruct (underlying a ranks v) as [u|] eqn:U.
 - destruct Dec as [Live Shape];destruct (simple_equal q w top rows sizes s r u (RecordRequests.value a t) R N F IM Live Shape (normalized_target _ _ _ _ _ _ Base T)) as [Bit E];fold z in Bit,E;split;auto;rewrite E;intuition congruence.
 - pose proof (simple_missing q w text s r R ltac:(lia) F (proj1 IM) Dec) as Zero;rewrite Len in Zero;fold z in Zero;rewrite Zero;split;[left;reflexivity|intuition discriminate].
Qed.
