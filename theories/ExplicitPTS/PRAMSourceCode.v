From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming CompactViews RecordRequests ParallelJudgments PRAMHeads
 PRAMNames PRAMTables PRAMClassifier PRAMClosed PRAMOperands PRAMRectExact PRAMChecks PRAMViews PRAMAtomic PRAMPackedOpen
 PRAMMarkIndex PRAMStepMark PRAMWords PRAMWordEval PRAMDispatch PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix
 PRAMDescriptors PRAMBaseData PRAMRangePort PRAMProbeLevels.
Import ListNotations.

Definition source_code addr (s:store) r (v:view):=let tag:=s 321 r in let x:=s 322 r in let y:=s 323 r in
 match v with missing=>tag=0|RecordRequests.literal (single a)=>tag=1 /\x=encode addr a
 |RecordRequests.literal (virtual_product a b)=>tag=2 /\x=encode addr a /\y=encode addr b
 |weakened k a=>tag=3 /\x=encode addr a /\y=k|applied a b=>tag=4 /\x=encode addr a /\y=encode addr b
 |component_rank p=>tag=5 /\x=p end.
Definition target_code addr (s:store) r t:=match t with single x=>s 324 r=0 /\s 325 r=encode addr x
 |virtual_product x y=>s 324 r=1 /\s 325 r=encode addr x /\s 326 r=encode addr y end.
Lemma scalar_read w top rows sizes s i e t:memory_image w top rows sizes s->source_base rows s (PRAMExpressions.value s i e) t->
 PRAMExpressions.value s i (scalar_at e)=token_word (root_token t).
Proof. intros M T;pose proof (source_natural _ _ _ _ _ _ _ M T) as [_ B];destruct (B 0 (MarkedCursor.tree_positive _)) as [W _];
 unfold scalar_at;rewrite evaluate_word,<-first_token;exact W. Qed.
Lemma tag_at_row s i p k:PRAMExpressions.value s i (has_tag p k)=Nat.b2n (s p i=?k).
Proof. reflexivity. Qed.
Lemma rank_code w top rows sizes s r addr a ranks v:memory_image w top rows sizes s->
 (forall b,source_base rows s (encode addr b) (RecordRequests.fetch a b))->source_code addr s r v->
 (forall p,v=component_rank p->s 207 p=encoded (ranks p))->
 PRAMExpressions.value s r rank_head=encoded (demand_rank (contents a ranks v)).
Proof.
 intros IM Base Des Rank;assert (Read:forall p b,s p r=encode addr b->PRAMExpressions.value s r (scalar_at (cell p))=token_word (root_token (RecordRequests.fetch a b))) by
 (intros p b P;apply (scalar_read w top rows sizes s r (cell p));[exact IM|cbn [cell PRAMExpressions.value];rewrite P;apply Base]).
 unfold rank_head;rewrite !choose_value,!tag_at_row;destruct v as [|[a0|a0 b0]|k x|x y|p];cbn [source_code] in Des;
 repeat match type of Des with _ /\ _=>destruct Des as [? Des] end;
 cbn [contents demand_rank head_rank];try (rewrite Des;reflexivity);
 repeat match goal with H:s 321 r=_ |- _=>rewrite H end;cbn [Nat.eqb Nat.b2n].
 - apply rank_payload;apply (Read 322 a0);assumption.
 - reflexivity.
 - apply rank_payload;apply (Read 322 x);assumption.
 - assert (WX:PRAMExpressions.value s r (scalar_at (cell 322))=token_word (root_token (RecordRequests.fetch a x))) by (apply Read;assumption).
   assert (WY:PRAMExpressions.value s r (scalar_at (cell 323))=token_word (root_token (RecordRequests.fetch a y))) by (apply Read;assumption).
   set (e:=choose (eq (scalar_at (cell 322)) (lit 2)) (scalar_at (cell 323)) (scalar_at (cell 322)));
   assert (V:PRAMExpressions.value s r e=if token_word (root_token (RecordRequests.fetch a x))=?2 then token_word (root_token (RecordRequests.fetch a y)) else token_word (root_token (RecordRequests.fetch a x))).
   { unfold e;rewrite choose_value;cbn [eq lit PRAMExpressions.value calculate];rewrite WX,WY;destruct (_=?2);reflexivity. }
   destruct (RecordRequests.fetch a x) as [u|j|[|i]|o b c] eqn:TX;try destruct o;cbn [root_token token_word] in V;
   try (match type of V with _=if ?guard then _ else _=>let N:=fresh in assert (N:guard=false) by (apply Nat.eqb_neq;lia);rewrite N in V end);
   first [exact (rank_payload s r e (RecordRequests.fetch a y) V)|apply (rank_payload s r e (rank u) V)|apply (rank_payload s r e (symbol j) V)|apply (rank_payload s r e (ClosedTarget.index (S i)) V)|
    apply (rank_payload s r e (ClosedTarget.node prod_tag b c) V)|apply (rank_payload s r e (ClosedTarget.node lam_tag b c) V)|apply (rank_payload s r e (ClosedTarget.node app_tag b c) V)].
 - cbn [PRAMExpressions.value cell];rewrite Des,(Rank p eq_refl);unfold rank_view;destruct (ranks p);reflexivity.
Qed.
