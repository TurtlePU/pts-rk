From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming BlockNames PRAMClosed PRAMNames PRAMClassifier
 PRAMInline PRAMOperands PRAMRectExact PRAMViews PRAMChecks PRAMScan PRAMProgram PRAMState PRAMKernels PRAMMarkIndex PRAMMarkProgram PRAMMarks
 PRAMArrows PRAMTrails PRAMPackedOpen PRAMStepCells PRAMStepPlan PRAMStepOpen PRAMDispatch PRAMMatrix.
Import ListNotations.

Definition width_index (s:store) p t:=forall j,j<ClosedTarget.size t->s 98 (p+j)=nth j (lengths t) 0.
Lemma subtree_resident rows p t j b:resident rows p t->subtree t j=Some b->resident rows (p+j) b.
Proof. intros [d [B L]] R;pose proof (subtree_arrays t d j) as E;rewrite R in E;destruct E as (a&c&h&E&J&_);
 assert (Span:j+ClosedTarget.size b<=ClosedTarget.size t) by
  (apply (f_equal (@length _)) in E;rewrite !length_app,!annotated_size in E;lia).
 exists h;split;[lia|];rewrite <-(nested_slice _ _ _ _ _ Span),L,E,<-J,<- (annotated_size b h);apply offset_slice. Qed.
Lemma physical_widths d w top s operand t:indexed_target d operand t->
 memory_image w top (rows d) (ends d) s->width_index s (ptr d operand) t.
Proof. intros (pre&post&front&back&h&At&Len&Start&Cells&Widths) [_ [_ Read]] j J;
 assert (Range:ptr d operand+j<length (rows d)) by (rewrite Cells,!length_app,annotated_size;lia);
 rewrite (proj2 (Read _ Range)),Widths;rewrite <-Start in At;rewrite At,PRAMClosed.interval_read by (rewrite sizes_length;exact J);
 rewrite (proj2 (node_kinds t));reflexivity. Qed.
Lemma width_root s a t:width_index s a t->s 98 a=ClosedTarget.size t.
Proof. intros W;specialize (W 0 (MarkedCursor.tree_positive t));rewrite Nat.add_0_r in W;unfold lengths in W;now rewrite root_at in W. Qed.
Definition is_hit {A} (x:option A):=match x with Some _=>true|None=>false end.
Definition token_guard (s:store) a k:=(S k<?s 98 a)&&(s 96 (a+k)=?11)&&(s 96 (S (a+k))=?7).
Lemma kind_code tok:(token_word tok=?11)=(kind_word tok=?1) /\(token_word tok=?7)=(kind_word tok=?2).
Proof. destruct tok as [r|j|k|o];try destruct o;cbn [kind_word token_word];split;try reflexivity;
 apply Nat.eqb_neq;lia. Qed.
Lemma physical_hit w rows sizes top s a t k:memory_image w top rows sizes s->resident rows a t->width_index s a t->
 token_guard s a k=is_hit (indexed_mark (kinds t) (lengths t) k).
Proof.
 intros IM R W;destruct IM as [[Token _] _];pose proof (resident_placed _ _ _ R) as [Bound View].
 assert (Read:forall j,j<ClosedTarget.size t->s 96 (a+j)=token_word (nth j (Intervals.prefix t) (rank_token 0))) by
 (intros j J;rewrite Token,<-View,(nested_read _ _ _ _ _ J Bound) by lia;reflexivity).
 assert (Codes:forall j,j<ClosedTarget.size t->(s 96 (a+j)=?11)=(nth j (kinds t) 0=?1) /\(s 96 (a+j)=?7)=(nth j (kinds t) 0=?2)).
 { intros j J;rewrite Read,<- (proj1 (node_kinds t)),(read_map kind_word (Intervals.prefix t) (rank_token 0) j) by (rewrite ?prefix_length;lia);apply kind_code. }
 unfold token_guard;rewrite (width_root _ _ _ W),<- (bounded_index t k);destruct (Nat.ltb_spec (S k) (ClosedTarget.size t)) as [K|K];[|reflexivity].
 replace (S (a+k)) with (a+S k) by lia;rewrite (proj1 (Codes k ltac:(lia))),(proj2 (Codes (S k) K));
 unfold indexed_mark;cbn [andb];destruct (nth k (kinds t) 0=?1),(nth (S k) (kinds t) 0=?2);reflexivity.
Qed.
Lemma redex_fields s old t k a b v:width_index s old t->subtree t k=Some (redex a b v)->
 let z:=old+k in s 98 z=ClosedTarget.size (redex a b v) /\
 s 98 (S z)=ClosedTarget.size (ClosedTarget.node lam_tag a b) /\s 98 (S (S z))=ClosedTarget.size a /\
 s 98 (old+(k+2+ClosedTarget.size a))=ClosedTarget.size b /\s 98 (old+(k+2+ClosedTarget.size a+ClosedTarget.size b))=ClosedTarget.size v.
Proof.
 intros W R z;pose proof (nodes_at t k) as Span;rewrite R in Span;destruct Span as (pre&post&Span&Len);
 apply (f_equal (@length _)) in Span;rewrite !length_app,!nodes_length in Span;cbn [redex ClosedTarget.size] in Span;
 pose proof (MarkedCursor.tree_positive a);pose proof (MarkedCursor.tree_positive b);pose proof (MarkedCursor.tree_positive v);
 pose proof (read_redex ClosedTarget.size _ _ _ _ _ R) as [A [B V]];unfold z;
 replace (S (S (old+k))) with (old+(k+2)) by lia;replace (S (old+k)) with (old+S k) by lia;
 rewrite !W by lia;unfold lengths;rewrite (field_head _ _ _ _ R),(first_child _ _ _ _ _ R ClosedTarget.size),A;
 replace (k+2+ClosedTarget.size a) with (k+(2+ClosedTarget.size a)) by lia;
 replace (k+(2+ClosedTarget.size a)+ClosedTarget.size b) with (k+(2+ClosedTarget.size a+ClosedTarget.size b)) by lia;auto.
Qed.
Lemma clear_value m s i:let v:=information m s i in clear v=
 select_step m s i && token_guard s (previous v) (offset v) &&(offset v+suffix v<=?s 98 (following v)).
Proof. intro v;unfold v,information,select_step,token_guard;cbn [clear offset previous following suffix];now rewrite !andb_assoc. Qed.
Lemma mark_some t k d:indexed_mark (kinds t) (lengths t) k=Some d->exists a b v,subtree t k=Some (redex a b v) /\
 d=Address (ClosedTarget.size (redex a b v)) (k+2+ClosedTarget.size a) (ClosedTarget.size b)
 (k+2+ClosedTarget.size a+ClosedTarget.size b) (ClosedTarget.size v).
Proof. rewrite indexed_mark_exact;destruct (subtree t k) as [[r|j|i|o f v]|];try discriminate;destruct o;try discriminate;
 destruct f as [r|j|i|o a b];try discriminate;destruct o;try discriminate;intro E;injection E as <-;exists a,b,v;auto. Qed.
Theorem step_verified q cap w rows sizes top s m r x y:
 r<q->PRAMNames.fits w (section_text rows)->memory_image w top rows sizes s->select_step m s r=true->
 prefix (width_for m s) q<=cap->let plan:=information m s r in let old:=previous plan in let new:=following plan in let k:=offset plan in
 resident rows old x->resident rows new y->width_index s old x->width_index s new y->
 semantics (checked_steps q cap (length (section_text rows)) m) s 277 r=Nat.b2n (check_mark x k y).
Proof.
 intros R Fits Image Active Room plan old new k X Y WX WY;set (text:=section_text rows) in *;
 destruct (resident_placed _ _ _ X) as [XB XV];destruct (resident_placed _ _ _ Y) as [YB YV];fold text in XB,XV,YB,YV;
 pose proof (width_root _ _ _ WX) as SizeX;pose proof (width_root _ _ _ WY) as SizeY;
 pose proof (clear_value m s r) as Go;change (clear plan=select_step m s r&&token_guard s old k&&(k+suffix plan<=?s 98 new)) in Go;
 rewrite Active,SizeY,(physical_hit w rows sizes top s old x k Image X WX) in Go;
 rewrite <-(indexed_arrow w text old new 0 x y k Fits XB YB XV YV);unfold mark_check;
 destruct (indexed_mark (kinds x) (lengths x) k) as [d|] eqn:Pick;[|apply bad_guard;auto].
 destruct (mark_some _ _ _ Pick) as (a&b&argt&Red&->);cbn [redex_length body_begin body_size arg_begin arg_size];
 destruct (redex_fields s old x k a b argt WX Red) as [RedLen [FnLen [AL [BL VL]]]];
 set (dn:=ClosedTarget.size (redex a b argt));set (skip:=ClosedTarget.size x-(k+dn));set (len:=ClosedTarget.size y-(k+skip));
 fold dn skip len in RedLen|-*;
 assert (Tail:suffix plan=skip) by (change (s 98 old-(k+s 98 (old+k))=skip);now rewrite SizeX,RedLen).
 assert (Gap:gap plan=len) by (change (s 98 new-(k+suffix plan)=len);now rewrite SizeY,Tail).
 assert (Body:body plan=old+(k+2+ClosedTarget.size a)) by
 (change (S (S (old+k))+s 98 (S (S (old+k)))=old+(k+2+ClosedTarget.size a));rewrite AL;lia).
 assert (Arg:arg plan=old+(k+2+ClosedTarget.size a+ClosedTarget.size b)) by
 (change (S (old+k)+s 98 (S (old+k))=old+(k+2+ClosedTarget.size a+ClosedTarget.size b));rewrite FnLen;cbn [ClosedTarget.size];lia).
 rewrite Tail in Go;cbn [is_hit andb] in Go;destruct (Nat.leb_spec (k+skip) (ClosedTarget.size y)) as [Enough|Small];[|apply bad_guard;auto].
 destruct (operand_offsets _ _ _ _ _ Red) as [Bpos Vpos];rewrite (operand_view _ _ _ _ Bpos),(operand_view _ _ _ _ Vpos);
 assert (BA:reads_at s (body plan) (annotate 0 b)) by (rewrite Body;apply (memory_reads w top rows sizes s);[exact Image|eapply subtree_resident;eassumption]).
 assert (VA:reads_at s (arg plan) (annotate 0 argt)) by (rewrite Arg;apply (memory_reads w top rows sizes s);[exact Image|eapply subtree_resident;eassumption]).
 assert (BSize:s 98 (body plan)=length (annotate 0 b)) by (rewrite Body,BL,annotations,annotated_size;reflexivity).
 assert (VSize:s 98 (arg plan)=length (annotate 0 argt)) by (rewrite Arg,VL,annotations,annotated_size;reflexivity).
 assert (Bound:k<=length text /\skip<=length text /\new+k+len<=length text) by
  (unfold len,skip in *;pose proof (ClosedTarget.subtree_bound _ _ _ Red);lia).
 destruct Bound as [K [Suf Target]];
 pose proof (live_step q cap w text m s r (annotate 0 argt) (annotate 0 b) R Fits (proj1 Image)) as Exec;fold plan k new old in Exec;
 specialize (Exec Active Go Room K ltac:(now rewrite Tail) ltac:(now rewrite Gap) BSize VSize BA VA);
 cbv zeta in Exec;fold plan k new old in Exec;rewrite Gap,Tail,RedLen in Exec;fold dn in Exec;
 replace (old+(k+dn)) with (old+k+dn) by lia;replace (new+(k+len)) with (new+k+len) by lia;exact Exec.
Qed.
