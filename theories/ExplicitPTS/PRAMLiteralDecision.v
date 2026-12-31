From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordRequests CompactViews ClosedTarget Intervals Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier
 PRAMOperands PRAMRectFirst PRAMRectExact PRAMViews PRAMChecks PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix
 PRAMWords PRAMWordEval PRAMAtomic PRAMAtomicRun PRAMBaseData PRAMSourceCode PRAMOrdinary PRAMOrdinaryRows PRAMOrdinaryBeta PRAMOrdinaryWeak
 PRAMHeads PRAMDescriptors PRAMDecodedSimple PRAMDecodedOpen PRAMDirectRows PRAMControllerInput PRAMControllerData PRAMRowFlag PRAMController PRAMInlineDecision.
Import ListNotations.

Local Opaque PRAMKernels.step PRAMKernels.semantics.
Theorem literal_request mode n q cap fresh stepcap w high rows sizes s r addr a ranks v t:r<q->0<length rows->
 (s 320 r=3 /\s 321 r<>3 /\s 321 r<>4 \/ (s 320 r=4 \/ s 320 r=5) /\s 321 r<>4)->
 PRAMNames.fits w (section_text rows)->memory_image w high rows sizes s->
 (forall x,source_base rows s (encode addr x) (fetch a x))->source_code addr s r v->target_code addr s r t->
 (forall p,v=component_rank p->s 207 p=encoded (ranks p))->(forall b arg,v<>applied b arg)->(forall k x,v=weakened k x->closed 0 (RecordRequests.value a t))->
 answer_word (semantics (schedule mode n q (length rows) cap fresh stepcap) s 279 r) (demand_value (contents a ranks v) (RecordRequests.value a t)).
Proof.
 intros R N Selector Fit IM Base V T Ranks NonApp Closed;
 set (z:=length rows);set (m:=simple_input mode n q z fresh s);destruct (all_states mode n q z cap fresh s) as [_ [_ [Keep _]]];fold m in Keep;
 pose proof (direct_result q w high rows sizes m r addr a ranks v t R N Fit (shared_image _ _ _ _ _ _ Keep IM)
  ltac:(intro x;apply (region_shared _ _ _ _ _ Keep (Base x))) (source_shared _ _ _ _ _ Keep V) (target_shared _ _ _ _ _ Keep T)
  ltac:(intros;rewrite Keep by (left;lia);now apply Ranks) NonApp Closed) as Result;
 rewrite outputs_at by exact R;unfold dispatched;destruct Selector as [[Op [K J]]|[[Op|Op] J]];rewrite Op;
 rewrite (proj2 (Nat.eqb_neq _ _) J);try rewrite (proj2 (Nat.eqb_neq _ _) K);exact Result.
Qed.
Theorem sort_request mode n q cap fresh stepcap w high rows sizes s r addr a ranks v:r<q->s 320 r=2->memory_image w high rows sizes s->
 (forall x,source_base rows s (encode addr x) (fetch a x))->source_code addr s r v->
 (forall p,v=component_rank p->s 207 p=encoded (ranks p))->
 semantics (schedule mode n q (length rows) cap fresh stepcap) s 279 r=Nat.b2n (match demand_rank (contents a ranks v) with Some _=>true|None=>false end).
Proof. intros R Op IM Base V Ranks;set (z:=length rows);set (m:=simple_input mode n q z fresh s);
 destruct (all_states mode n q z cap fresh s) as [_ [_ [Keep _]]];fold m in Keep;rewrite outputs_at,Op by exact R;
 apply (sort_result q w high rows sizes m r addr a ranks v R (shared_image _ _ _ _ _ _ Keep IM)
  ltac:(intro x;apply (region_shared _ _ _ _ _ Keep (Base x))) (source_shared _ _ _ _ _ Keep V)
  ltac:(intros;rewrite Keep by (left;lia);now apply Ranks)).
Qed.
