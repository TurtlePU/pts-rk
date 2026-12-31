From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes CompactViews ParallelJudgments RecordRequests RequestSlots RequestSources RequestFormat
 Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier PRAMOperands PRAMRectExact PRAMViews PRAMChecks
 PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMWords PRAMWordViews PRAMWordEval PRAMBaseData
 PRAMSourceCode PRAMOrdinaryRows PRAMFreshRun PRAMDispatch.
Import ListNotations.

Definition descriptor xs D site req (s:store) i:=forall a,s (RequestFormat.port a) i=RequestFormat.word xs D site req a.
Definition fee xs D a req:=match req with Some x=>PRAMDispatch.charge xs D a x|None=>1 end.
Lemma source_described xs D site req s i:descriptor xs D site req s i->
 source_code (RequestSources.ptr xs) s i (RequestFormat.operand xs D req).
Proof. intro H;pose proof (H shape) as Tag;pose proof (H source1) as A;pose proof (H source2) as B;
 destruct req as [[p|p o f|x y|l r|]|];cbn [word port operand] in Tag,A,B|-*;
 try destruct (RecordRequests.source xs D p) as [|[x0|x0 y0]|k x0|x0 y0|p0] eqn:E;
 cbn [source_code view_word triple] in *;intuition congruence. Qed.
Lemma target_described xs D site req s i f:descriptor xs D site req s i->target_of req=Some f->target_code (RequestSources.ptr xs) s i f.
Proof. intros H Target;pose proof (H paired) as Q;pose proof (H target1) as A;pose proof (H target2) as B;
 cbn [port word] in Q,A,B;rewrite Target in Q,A,B;destruct f;cbn [target_word target_code] in *;auto. Qed.
Lemma formula_width xs s i a f:(forall x,width_word s (encode (RequestSources.ptr xs) x)=ClosedTarget.size (RecordRequests.fetch a x))->
 target_code (RequestSources.ptr xs) s i f->width_formula s (s 324 i) (s 325 i) (s 326 i)=ClosedTarget.size (RecordRequests.value a f).
Proof. intros Base;destruct f as [x|x y];cbn [target_code];intros [Q P];unfold width_formula;rewrite Q;cbn [Nat.eqb];
 [rewrite P;apply Base|destruct P as [X Y];rewrite X,Y,!Base;reflexivity]. Qed.
Lemma use_false xs p:has_use xs p=false->match tag_at xs p with Some (eUse _)=>False|_=>True end.
Proof. unfold has_use;rewrite (proj1 (RequestSlots.meta xs p));destruct (tag_at xs p) as [t|];[destruct t|];cbn;auto;discriminate. Qed.
Lemma ordinary_bound xs D site req s i a:descriptor xs D site req s i->
 (forall x,width_word s (encode (RequestSources.ptr xs) x)=ClosedTarget.size (RecordRequests.fetch a x))->width_at s i<=fee xs D a req.
Proof.
 intros H Base;pose proof (H RequestFormat.operation) as Op;change (s 320 i=kind_of xs req) in Op;unfold width_at;rewrite Op;
 destruct req as [[p|p o f|x y|l r|]|];cbn [kind_of fee charge Nat.eqb andb];try lia.
 - destruct o as [|j];cbn [Nat.eqb andb];[|destruct (has_use xs p);cbn;lia].
   pose proof (formula_width xs s i a f Base (target_described _ _ _ _ _ _ f H eq_refl)) as W;
   destruct ((s 321 i=?3)||(s 321 i=?4));lia.
 - pose proof (H shape) as T;change (s 321 i=1) in T;rewrite T;cbn;lia.
Qed.
Lemma fresh_bound xs D site req s i a:descriptor xs D site req s i->
 (forall x,width_word s (encode (RequestSources.ptr xs) x)=ClosedTarget.size (RecordRequests.fetch a x))->fresh_width s i<=fee xs D a req.
Proof.
 intros H Base;pose proof (H RequestFormat.operation) as Op;change (s 320 i=kind_of xs req) in Op;unfold fresh_width;rewrite Op;
 destruct req as [[p|p o f|x y|l r|]|];cbn [kind_of fee charge Nat.eqb andb];try lia.
 destruct o as [|j];cbn [Nat.eqb andb];[lia|];destruct (has_use xs p) eqn:Used;[cbn;lia|];cbn [Nat.eqb andb];
 pose proof (source_described _ _ _ _ _ _ H) as V;cbn [operand] in V;
 pose proof (target_described _ _ _ _ _ _ f H eq_refl) as Target;
 destruct (RecordRequests.source xs D p) as [|[u|u v]|k u|u v|u] eqn:Source;
 cbn [source_code] in V;repeat match goal with W:_ /\ _ |- _=>destruct W end;
 match goal with T:s 321 i=_ |- _=>rewrite T end;cbn [Nat.eqb andb];try lia.
 match goal with T:s 322 i=_ |- _=>rewrite T,Base end;
 destruct (Nat.leb_spec (ClosedTarget.size (RecordRequests.fetch a u)) (width_word s (s 325 i))) as [Fits|TooLarge];[|lia].
 destruct f as [x|x y];cbn [charge RecordRequests.value] in *.
 - try rewrite Source;pose proof (use_false xs p Used);destruct (tag_at xs p) as [t|];[destruct t|];try contradiction;lia.
 - destruct Target as [_ [X _]];rewrite X,Base in Fits;cbn [ClosedTarget.size];lia.
Qed.
