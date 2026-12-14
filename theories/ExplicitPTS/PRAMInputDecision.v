From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMScopeFields FileBindings
 TreeScopeBanks CompactViews CompactScope CompactRecords ParallelJudgments RecordRequests RecordContents RecordDecision ClosedTarget Intervals FileRankDriver
 RAMEraseStorage OperandArena RawIntervals RAMForestDirectory RequestFormat RequestSources RequestDecode RequestLayout RequestBudget
 PRAMClosed PRAMNames PRAMTables PRAMClassifier PRAMOperands PRAMRectFirst PRAMRectExact PRAMViews PRAMChecks PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix
 PRAMHeads PRAMDispatch PRAMMatrixFile PRAMFreshRun PRAMSlotBudget PRAMControllerInput PRAMControllerData
 PRAMController PRAMInputBounds PRAMDirectory PRAMFile PRAMLocalDecision.
Import ListNotations.

Lemma shared_owner xs D p k u j x:nth_error (at_node xs D p) k=Some (type_test u (statement_field j) (single x))->
 exists g,tag_at xs p=Some (eUse g).
Proof.
 unfold at_node;destruct (tag_at xs p) as [t|];try destruct t;try destruct (is_pi _ _);
 destruct k as [|[|[|[|k]]]];cbn [nth_error];try discriminate;try (destruct k;discriminate);eauto.
Qed.
Lemma no_use xs h p j:TreeScopeBanks.flag xs h=true->tag_at xs p<>Some (eUse j).
Proof.
 unfold TreeScopeBanks.flag;rewrite forallb_forall;intros All Tag;
 assert (P:p<length xs) by (apply nth_error_Some;unfold tag_at in Tag;intro Z;rewrite Z in Tag;discriminate).
 specialize (All p ltac:(apply in_seq;lia));unfold checked,TreeScopeBanks.local in All;rewrite Tag in All;
 change ((j<?0)=true) in All;apply Nat.ltb_lt in All;lia.
Qed.
Definition format_input mode xs f k h cat s:=if mode:bool then TreeScopeBanks.flag xs h=true else
 scoped_file f=true /\k=entries f /\cat=table xs f /\prefix_ok xs s 55.
Lemma site_geometry mode xs f k h b sp w hi cat s i:CompactRecords.represents xs f->framed_region xs->
 format_input mode xs f k h cat s->i<RequestLayout.lanes mode (length xs)->
 statement_data mode xs (file_indices xs k) w hi cat s (site mode (length xs) i) (RequestLayout.row mode xs k h b sp i).
Proof.
 intros Rep F Mod I;destruct mode;cbn [format_input] in Mod;unfold RequestLayout.row.
 - destruct (i<?4*length xs);[destruct ((2<=?i/4)&&(i/4<?RAMFrameLanes.ends xs 2))|destruct (i<?5*length xs);[destruct (i-4*length xs<?h)|]];try exact Logic.I.
   unfold RequestLayout.ordinary;destruct (nth_error (at_node xs (file_indices xs k) (i/4)) (i mod 4)) as [[p|p [|j] [x|x y]|x y|u t|]|] eqn:Req;try exact Logic.I.
   destruct (shared_owner _ _ _ _ _ _ _ Req) as [g G];exfalso;exact (no_use xs h _ _ Mod G).
 - destruct Mod as [Sc [-> [-> Dir]]];unfold RequestLayout.ordinary;destruct (nth_error (at_node xs (file_indices xs (entries f)) (i/4)) (i mod 4)) as [[p|p [|j] [x|x y]|x y|u t|]|] eqn:Req;try exact Logic.I.
   split;[reflexivity|exists f;split;[exact Rep|split;[exact Sc|split;[exact Dir|split;[reflexivity|]]]]].
   assert (Owner:i/4<length xs) by (apply Nat.div_lt_upper_bound;cbn [RequestLayout.lanes] in I;lia).
   apply (nonpath_inputs xs f (cells xs) (widths xs) (position xs) (extent xs) w hi (RAMEraseStorage.value xs) (i/4)
    (type_test p (statement_field j) (single x)) Rep Sc (full_arena xs w hi (table xs f) F (origin_file _ _ Rep)) Owner (nth_error_In _ _ Req));discriminate.
Qed.
Lemma tape_width xs f p:CompactRecords.represents xs f->ClosedTarget.size (read_raw xs p)<=length xs.
Proof. intro Rep;pose proof (origin_file _ _ Rep) as T;destruct (raw_address_cases xs p T) as [[v [X A]]|Z].
 - rewrite (read_raw_valid _ _ _ X);pose proof (located_size _ _ _ X);rewrite raw_length in H;lia.
 - unfold read_raw;rewrite Z,Nat.eqb_refl;cbn [ClosedTarget.size];destruct T as [x [_ [_ N]]];pose proof (nonempty_size x);lia.
Qed.
Lemma tape_positive xs f:CompactRecords.represents xs f->0<length xs.
Proof. intro Rep;destruct (origin_file _ _ Rep) as [x [_ [_ <-]]];apply nonempty_size. Qed.

Theorem nonpath_rows mode xs f k h b sp bits cat s:
 let n:=length xs in let w:=4+bits in let hi:=S n in let q:=RequestLayout.lanes mode n in let cap:=10*(n+1) in
 let d:=RAMEraseStorage.arena xs w hi cat in let z:=length (rows d) in let D:=file_indices xs k in let a:=data_for xs (RAMEraseStorage.value xs) in
 let req:=RequestLayout.row mode xs k h b sp in let own:=site mode n in let ranks:=fun p=>decode_rank (s 207 p) in
 CompactRecords.represents xs f->format_input mode xs f k h cat s->inputs_fit bits xs->memory_image w hi (rows d) (PRAMDispatch.ends d) s->
 (forall i,i<q->descriptor xs D (own i) (req i) s i)->
 forall i,i<q->(forall p t,req i<>Some (path_test p t))->
 semantics (schedule mode n q z cap cap n) s 279 i=Nat.b2n (answer_of xs D a ranks (req i)).
Proof.
 intros n w hi q cap d z D a req own ranks Rep Format Words IM Des i I NP.
 assert (F:framed_region xs) by (apply (every_record Framing.library),framing_exact,Rep).
 pose proof (origin_file _ _ Rep) as Tree;pose proof (raw_width xs bits cat Words) as Width;fold n w hi d in Width.
 assert (Raw:reads_raw xs a) by (intros p t X;apply (read_raw_valid _ _ _ X)).
 assert (Paths:reads_paths xs a) by (exact (proj2 (proj2 (contents_laws xs)))).
 pose proof (row_budget mode xs k a f h b sp Rep Raw Paths ltac:(intro;apply (tape_width xs f _ Rep))) as Fee;fold cap n q D req in Fee.
 destruct (worker_caps mode xs D own req q cap cap w hi cat s F Tree IM Des Fee Fee) as [Ord Fresh];
 fold n d z in Ord,Fresh.
 assert (N:0<z) by (unfold z,d;cbn [RAMEraseStorage.arena arena_for rows];rewrite length_app,prefix_size;lia).
 apply (typed_row mode xs D w hi cat q cap cap n s i (own i) (req i) ranks F Tree Width IM N I (Des i I)
  (regular_row mode xs k h b sp i) NP);[intros p _;unfold ranks;destruct (s 207 p);reflexivity|
  apply (site_geometry mode xs f k h b sp w hi cat s i Rep F Format I)|exact Ord|exact Fresh].
Qed.
