From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier CompactViews RecordRequests ParallelJudgments
 PRAMOperands PRAMRectExact PRAMViews PRAMChecks PRAMPieces PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix
 PRAMWords PRAMWordEval PRAMAtomic PRAMAtomicRun PRAMBaseData PRAMSourceCode PRAMHeads PRAMDescriptors PRAMSimplePlan PRAMSimpleRun PRAMDecodedSimple PRAMBorrow.
Import ListNotations.

Definition answer_word n b:=PRAMAtomicRun.binary n /\(n=1<->b=true).
Lemma answer_bit n b:answer_word n b<->n=Nat.b2n b.
Proof. unfold answer_word,PRAMAtomicRun.binary;destruct b;cbn [Nat.b2n];intuition congruence. Qed.
Lemma direct_meaning a ranks v t:(forall b arg,v<>applied b arg)->(forall k x,v=weakened k x->closed 0 t)->
 (underlying a ranks v=Some t<->demand_value (contents a ranks v) t=true).
Proof. intros NoApp Closed;destruct v as [|f|k x|b arg|p];cbn [underlying contents demand_value];try (exfalso;apply (NoApp b arg);reflexivity).
 - intuition discriminate.
 - rewrite compare_view_exact;cbn [meaning];intuition congruence.
 - rewrite compare_view_exact;cbn [meaning];rewrite weakening_at_closed_target by (apply (Closed k x);reflexivity);intuition congruence.
 - unfold rank_view;destruct (ranks p);cbn [option_map demand_value];[rewrite compare_view_exact;cbn [meaning];intuition congruence|intuition discriminate].
Qed.
Theorem direct_result q w top rows sizes s r addr a ranks v t:r<q->0<length rows->PRAMNames.fits w (section_text rows)->memory_image w top rows sizes s->
 (forall b,source_base rows s (encode addr b) (RecordRequests.fetch a b))->source_code addr s r v->target_code addr s r t->
 (forall p,v=component_rank p->s 207 p=encoded (ranks p))->(forall b arg,v<>applied b arg)->(forall k x,v=weakened k x->closed 0 (RecordRequests.value a t))->
 answer_word (semantics (simple_requests q (length rows)) s 273 r) (demand_value (contents a ranks v) (RecordRequests.value a t)).
Proof. intros R N F IM Base S T Rank Other Closed;destruct (decoded_simple q w top rows sizes s r addr a ranks v t R N F IM Base S T Rank) as [_ [Bit B]];
 split;auto;rewrite B;apply direct_meaning;assumption. Qed.
Theorem sort_result q w top rows sizes s r addr a ranks v:r<q->memory_image w top rows sizes s->
 (forall b,source_base rows s (encode addr b) (RecordRequests.fetch a b))->source_code addr s r v->
 (forall p,v=component_rank p->s 207 p=encoded (ranks p))->
 let z:=semantics (simple_requests q (length rows)) s in
 Nat.b2n (negb (z 274 r=?0))=Nat.b2n (match demand_rank (contents a ranks v) with Some _=>true|None=>false end).
Proof. intros R IM Base S Rank z;unfold z,simple_requests;rewrite !PRAMProbeLevels.semantics_cat;cbn [semantics];rewrite at_other,atomic_kept by lia;
 rewrite (inputs_retained false q _ 274 ltac:(lia) ltac:(lia)),atomic_kept by lia;rewrite (inputs_retained true q _ 274 ltac:(lia) ltac:(lia));
 destruct (setup_values q s r R) as [H _];rewrite H;unfold head_value;rewrite (rank_code _ _ _ _ _ _ _ _ _ _ IM Base S Rank);destruct (demand_rank _);reflexivity.
Qed.
