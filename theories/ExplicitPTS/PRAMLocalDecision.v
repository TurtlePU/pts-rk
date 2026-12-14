From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordRequests CompactViews CompactScope CompactRecords ParallelJudgments RecordDecision ClosedTarget Intervals Streaming
 RAMEraseStorage OperandArena RAMParents RawIntervals RAMForestDirectory RequestFormat RequestSources RequestDecode
 PRAMClosed PRAMNames PRAMTables PRAMClassifier PRAMOperands PRAMRectFirst PRAMRectExact PRAMViews PRAMChecks PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix
 PRAMWords PRAMWordEval PRAMAtomic PRAMAtomicRun PRAMBaseData PRAMSourceCode PRAMOrdinary PRAMOrdinaryRows PRAMHeads PRAMDescriptors
 PRAMDispatch PRAMMatrixFile PRAMFreshRun PRAMSlotBudget PRAMDecodedSimple PRAMDecodedOpen PRAMDirectRows PRAMControllerInput PRAMControllerData
 PRAMRowFlag PRAMController PRAMInlineDecision PRAMLiteralDecision PRAMBorrowedRow.
Import ListNotations.

(** Only borrowed statement requests refer to a file directory. The scope,
    provenance, and target-interval conditions are properties of the tape. *)
Definition statement_data mode xs D w top cat s site req:Prop:=
 match req with Some (type_test p (statement_field j) (single x))=>
 mode=false /\exists f,CompactRecords.represents xs f /\scoped_file f=true /\prefix_ok xs s 55 /\cat=table xs f /\
 shared_inputs xs (RAMEraseStorage.arena xs w top cat) (data_for xs (RAMEraseStorage.value xs)) site p (RecordRequests.source xs D p) j x
 |_=>True end.
Definition answer_of xs D a ranks req:=match req with None=>true|Some d=>RecordDecision.test xs D a ranks d end.

Lemma unused_beta addr s r v:(forall x y,v<>applied x y)->source_code addr s r v->s 321 r<>4.
Proof. intros No V;destruct v as [|[x|x y]|k x|x y|p];cbn [source_code] in V;try lia;exfalso;apply (No x y);reflexivity. Qed.

Local Opaque PRAMKernels.step PRAMKernels.semantics.
Theorem typed_row mode xs D w high cat q cap fresh stepcap s i site req ranks:
 let d:=RAMEraseStorage.arena xs w high cat in let a:=data_for xs (RAMEraseStorage.value xs) in let n:=length xs in let z:=length (rows d) in
 framed_region xs->physical_tree xs->width_ok d->memory_image w high (rows d) (PRAMDispatch.ends d) s->0<z->
 i<q->descriptor xs D site req s i->regular req->(forall p t,req<>Some (path_test p t))->
 (forall p,operand xs D req=component_rank p->s 207 p=encoded (ranks p))->
 statement_data mode xs D w high cat s site req->
 prefix (width_at (ordinary_input mode n q z fresh s)) q<=cap->prefix (fresh_width (table_input mode n z s)) q<=fresh->
 semantics (schedule mode n q z cap fresh stepcap) s 279 i=Nat.b2n (answer_of xs D a ranks req).
Proof.
 intros d a n z F Tree Width IM Nonempty I Des Regular NonPath Rank Shared Room Fresh;
 destruct Width as [Fit Depth];pose proof (file_bases _ w high cat s F Tree IM) as Base;fold d a in Base.
 pose proof (Des RequestFormat.operation) as Op;change (s 320 i=kind_of xs req) in Op;
 pose proof (source_described _ _ _ _ _ _ Des) as V;destruct req as [[p|p o t|x y|p t|]|];
 cbn [operand] in V,Rank;cbn [kind_of] in Op;cbn [answer_of RecordDecision.test].
 - apply (sort_request mode n q cap fresh stepcap w high (rows d) (PRAMDispatch.ends d) s i (RequestSources.ptr xs) a ranks _ I Op IM Base V Rank).
 - pose proof (target_described _ _ _ _ _ _ t Des eq_refl) as Target;destruct o as [|j].
   + apply answer_bit;apply (ordinary_type mode xs D q cap fresh stepcap w high (rows d) (PRAMDispatch.ends d) s i (RequestSources.ptr xs) a ranks p t I Nonempty Op Fit IM Base V Target Rank Room).
   + destruct t as [x|x y];[destruct x as [t|v|l]|];try contradiction.
     destruct Shared as [-> (f&Rep&Scope&Dir&Cat&Data)];subst cat;fold d a in Data;
     assert (BO:s 320 i=4\/s 320 i=5) by (rewrite Op;destruct (has_use xs p);auto).
     assert (Closed:ClosedTarget.closed 0 (fetch a (raw_at t))) by (apply Data).
     assert (Direct:forall v,source_code (RequestSources.ptr xs) s i v->
       (forall p0,v=component_rank p0->s 207 p0=encoded (ranks p0))->(forall b arg,v<>applied b arg)->
       answer_word (semantics (schedule false n q z cap fresh stepcap) s 279 i) (demand_value (contents a ranks v) (fetch a (raw_at t)))).
     { intros v0 Sv Rh Other;apply (literal_request false n q cap fresh stepcap w high (rows d) (PRAMDispatch.ends d) s i (RequestSources.ptr xs) a ranks v0 (single (raw_at t)) I Nonempty);
       [right;split;[exact BO|exact (unused_beta _ _ _ _ Other Sv)]|exact Fit|exact IM|exact Base|exact Sv|exact Target|exact Rh|exact Other|intros;exact Closed]. }
     apply answer_bit;destruct (RecordRequests.source xs D p) as [|fo|k x|x y|p0] eqn:Source;
     try solve [apply Direct;[exact V|exact Rank|discriminate]].
     rewrite outputs_at by exact I;destruct V as [Kind Args];rewrite Kind;unfold dispatched;destruct BO as [K|K];rewrite K;
       exact (borrowed_result xs f D w high q fresh s i site p j t x y Rep Scope Dir F Tree I Des Source Data (conj Fit Depth) IM Fresh).
 - pose proof (target_described _ _ _ _ _ _ (single y) Des eq_refl) as Target;
   apply answer_bit;eapply (literal_request mode n q cap fresh stepcap w high (rows d) (PRAMDispatch.ends d) s i (RequestSources.ptr xs) a ranks (RecordRequests.literal (single x)) (single y));
   [exact I|exact Nonempty|left;destruct V as [K _];lia|exact Fit|exact IM|exact Base|exact V|exact Target|exact Rank|discriminate|intros;discriminate].
 - exfalso;apply (NonPath p t);reflexivity.
 - apply impossible_row;assumption.
 - apply idle_row;assumption.
Qed.
