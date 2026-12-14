From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordRequests CompactViews ClosedTarget Intervals Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier
 PRAMOperands PRAMRectFirst PRAMRectExact PRAMViews PRAMChecks PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix
 PRAMRetain PRAMWords PRAMWordEval PRAMAtomic PRAMAtomicRun PRAMBaseData PRAMStepMark PRAMArrows PRAMMarkIndex PRAMPackedOpen
 PRAMWordViews PRAMSourceCode PRAMOrdinary PRAMOrdinaryRows PRAMOrdinaryBeta PRAMOrdinaryWeak PRAMDecodedSimple PRAMInline.
Import ListNotations.

Lemma application_addresses xs D p x y:RecordRequests.source xs D p=applied x y->
 exists b arg,x=raw_at b /\y=erased_at arg.
Proof. unfold RecordRequests.source;destruct (tag_at xs p) as [t|];[destruct t|];try discriminate;
 repeat match goal with |-context[if ?b then _ else _]=>destruct b end;try discriminate;intros E;injection E as <- <-;eauto. Qed.
Lemma even_resident rows s p t:source_base rows s (2*p) t->resident rows p t.
Proof. intros [[k [Odd _]]|[j [E [R W]]]];[lia|replace p with j by lia;exact R]. Qed.
Lemma body_read w top rows sizes s p t code:memory_image w top rows sizes s->code=2*p->source_base rows s code t->
 width_word s code=ClosedTarget.size t /\reads_at s (code/2) (annotate 0 t).
Proof. intros M -> B;split;[exact (proj1 (source_natural _ _ _ _ _ _ _ M B))|];
 replace (2*p/2) with p by (rewrite Nat.mul_comm,Nat.div_mul by lia;reflexivity);
 apply (memory_reads _ _ _ _ _ _ _ M (even_resident _ _ _ _ B)). Qed.
Theorem inline_body xs D p q cap s r addr a x y t w top rows sizes:
 r<q->s 320 r=3->RecordRequests.source xs D p=applied x y->
 memory_image w top rows sizes s->(forall b,source_base rows s (encode addr b) (RecordRequests.fetch a b))->
 source_code addr s r (applied x y)->target_code addr s r t->prefix (width_at s) q<=cap->
 let z:=semantics (ordinary q cap) s 276 r in binary z /\
 (z=1<->demand_value (Some (beta (RecordRequests.fetch a x) (RecordRequests.fetch a y))) (RecordRequests.value a t)=true).
Proof. intros R Op V IM Base [K [X Y]] Target Room z;destruct (application_addresses _ _ _ _ _ V) as (b&arg&->&->);
 pose proof (body_read _ _ _ _ _ _ _ _ IM eq_refl (Base (raw_at b))) as [BW Br];
 pose proof (body_read _ _ _ _ _ _ _ _ IM eq_refl (Base (erased_at arg))) as [AW Ar];
 pose proof (target_natural _ _ _ _ _ _ _ _ _ IM Base Target) as Tar;
 pose proof (ordinary_beta q cap s r (fetch a (erased_at arg)) (fetch a (raw_at b)) _ R Op K Room Tar ltac:(rewrite X;exact BW) ltac:(rewrite Y;exact AW)
 ltac:(rewrite X;exact Br) ltac:(rewrite Y;exact Ar)) as E;fold z in E;rewrite E;split;[apply binary_bool|];
 cbn [demand_value];rewrite compare_view_exact;cbn [meaning];rewrite <-inline_open;destruct (generated_eq _ _ _);intuition discriminate.
Qed.
Theorem inline_weak q cap s r addr a k x t w top rows sizes:r<q->s 320 r=3->
 memory_image w top rows sizes s->(forall b,source_base rows s (encode addr b) (RecordRequests.fetch a b))->
 source_code addr s r (weakened k x)->target_code addr s r t->prefix (width_at s) q<=cap->
 let z:=semantics (ordinary q cap) s 276 r in binary z /\
 (z=1<->demand_value (Some (displaced k (RecordRequests.fetch a x))) (RecordRequests.value a t)=true).
Proof. intros R Op IM Base [K [X Y]] Target Room z;
 pose proof (target_natural _ _ _ _ _ _ _ _ _ IM Base Target) as Tar;
 destruct (ordinary_weak q cap s r (RecordRequests.fetch a x) _ R Op K Room Tar
 ltac:(rewrite X;exact (source_natural _ _ _ _ _ _ _ IM (Base x)))) as [Bit E];
 fold z in Bit,E;split;auto;rewrite E,Y;cbn [demand_value];rewrite compare_view_exact;reflexivity.
Qed.
