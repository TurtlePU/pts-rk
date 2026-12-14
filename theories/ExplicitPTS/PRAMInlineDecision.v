From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordRequests CompactViews ClosedTarget Intervals Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier
 PRAMOperands PRAMRectFirst PRAMRectExact PRAMViews PRAMChecks PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix
 PRAMWords PRAMWordEval PRAMAtomic PRAMAtomicRun PRAMBaseData PRAMSourceCode PRAMOrdinary PRAMOrdinaryRows PRAMOrdinaryBeta PRAMOrdinaryWeak
 PRAMHeads PRAMDescriptors PRAMDecodedSimple PRAMDecodedOpen PRAMDirectRows PRAMControllerInput PRAMControllerData PRAMRowFlag.
Import ListNotations.

Lemma source_shared addr s u r v:shares_input s u->source_code addr s r v->source_code addr u r v.
Proof. intros K;destruct v as [|[x|x y]|k x|x y|p];cbn [source_code];repeat rewrite K by (right;lia);auto. Qed.
Lemma target_shared addr s u r t:shares_input s u->target_code addr s r t->target_code addr u r t.
Proof. intros K;destruct t;cbn [target_code];repeat rewrite K by (right;lia);auto. Qed.
Lemma region_shared rows s u ptr t:shares_input s u->source_base rows s ptr t->source_base rows u ptr t.
Proof. intros K [I|[p [A [R W]]]];[left;exact I|right;exists p;split;auto;split;auto];intros k B;rewrite K by (left;lia);apply W,B. Qed.

Theorem ordinary_type mode xs D q cap fresh stepcap w high rows sizes s r addr a ranks p t:
 let n:=length xs in let z:=length rows in let v:=RecordRequests.source xs D p in
 r<q->0<z->s 320 r=3->PRAMNames.fits w (section_text rows)->memory_image w high rows sizes s->
 (forall x,source_base rows s (encode addr x) (fetch a x))->source_code addr s r v->target_code addr s r t->
 (forall b,v=component_rank b->s 207 b=encoded (ranks b))->prefix (width_at (ordinary_input mode n q z fresh s)) q<=cap->
 answer_word (semantics (PRAMController.schedule mode n q z cap fresh stepcap) s 279 r) (demand_value (contents a ranks v) (RecordRequests.value a t)).
Proof.
 intros n z v R N Op Fit IM Base S T Rank Room;destruct (all_states mode n q z cap fresh s) as [_ [_ [A [U _]]]];
 set (m:=simple_input mode n q z fresh s);set (u:=ordinary_input mode n q z fresh s);fold m in A;fold u in U,Room;
 assert (Bru:forall b,source_base rows u (encode addr b) (fetch a b)) by (intros;eapply region_shared;[exact U|apply Base]).
 assert (Brm:forall b,source_base rows m (encode addr b) (fetch a b)) by (intros;eapply region_shared;[exact A|apply Base]).
 assert (IMu:memory_image w high rows sizes u) by (eapply shared_image;eassumption).
 assert (IMm:memory_image w high rows sizes m) by (eapply shared_image;eassumption).
 pose proof (target_shared _ _ _ _ _ U T) as Tu;pose proof (target_shared _ _ _ _ _ A T) as Tm;
 pose proof (source_shared _ _ _ _ _ U S) as Su;pose proof (source_shared _ _ _ _ _ A S) as Sm.
 assert (Ru:forall b,v=component_rank b->m 207 b=encoded (ranks b)) by (intros;rewrite A by (left;lia);auto).
 assert (Direct:(forall b arg,v<>applied b arg)->(forall k x,v<>weakened k x)->
    answer_word (u 273 r) (demand_value (contents a ranks v) (RecordRequests.value a t))).
 { intros App Weak;apply (direct_result q w high rows sizes m r addr a ranks v t R N Fit IMm Brm Sm Tm Ru App);intros;exfalso;eapply Weak;eassumption. }
 rewrite outputs_at by exact R;rewrite Op;cbn [dispatched Nat.eqb];fold m u;unfold v in *;destruct (RecordRequests.source xs D p) as [|[x|x y]|k x|x arg|p0] eqn:Source;
 cbn [source_code] in S;repeat match type of S with _ /\ _=>destruct S as [? S] end;
 repeat match goal with H:s 321 r=_ |- _=>rewrite H end;cbn [Nat.eqb orb andb];try solve [apply Direct;discriminate].
 - apply (inline_weak q cap u r addr a k x t w high rows sizes R ltac:(rewrite U by (right;lia);exact Op) IMu Bru Su Tu Room).
 - apply (inline_body xs D p q cap u r addr a x arg t w high rows sizes R ltac:(rewrite U by (right;lia);exact Op) Source IMu Bru Su Tu Room).
Qed.
