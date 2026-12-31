From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec FrameDriver PRAMProgram PRAMState PRAMScan PRAMInputBounds
 TheoremFile ClosedTarget CompactViews CompactRefinement CompactMachine CompactScope CompactRecords RAMScopeFields RAMScopeLanes RAMFrameLanes RecordContents
 RecordRequests FileBindings RecordDecision RawIntervals OperandArena RAMEraseStorage RankCoverage FileRanks FileRankDriver
 RequestLayout RequestDecision RAMCompactPreparation.

Lemma payloads_fit ws bits:Forall (fun w=>w<2^bits) ws->inputs_fit bits (records ws).
Proof.
 intros W i t T;assert (I:i<length ws/4).
 { destruct (Nat.lt_ge_cases i (length ws/4));auto;unfold tag_at in T;rewrite outside_row in T by assumption;discriminate. }
 unfold tag_at in T;rewrite inside_row in T by exact I;apply raw_arg in T;rewrite T.
 apply (proj1 (Forall_forall _ _) W);unfold array;apply nth_In.
 pose proof (Nat.div_mod (length ws) 4 ltac:(lia));lia.
Qed.
Lemma on_scoped ws bits s (P:prepared ws bits s) f:
 let xs:=records ws in CompactRecords.represents xs f->scoped_file f=true->
 let a:=data_for xs (RAMEraseStorage.value xs) in let D:=file_indices xs (entries f) in
 forall h b sp,RequestDecision.accepts xs (entries f) false h b sp
  (test xs D a (fun i=>decode_rank (s 207 i))) <->accepted (out (verify f))=true.
Proof.
 intros xs Rep Sc a D h b sp;unfold RequestDecision.accepts;rewrite compact_rows.
 pose proof (ranks ws bits s P) as R;cbv zeta in R;fold xs in R.
 rewrite (file_count _ _ Rep) in R;fold D in R.
 assert (F:framed Framing.library xs=true) by (apply framing_exact,Rep).
 pose proof (source_word xs _ D _ s F R a) as E.
 assert (T:forall d,test xs D a (fun i=>decode_rank (s 207 i)) d=test xs D a (computed xs D (scan_depth (length xs))) d)
  by (intros [];cbn [test];now rewrite ?E).
 assert (Raw:reads_raw xs a) by (intros p t Y;exact (read_raw_valid _ _ _ Y)).
 assert (Code:reads_proofs xs a) by apply array_proofs.
 assert (Paths:reads_paths xs a) by exact (proj2 (proj2 (contents_laws xs))).
 rewrite <-(file_with_computed_ranks xs a f _ (PRAMScan.covers _) Rep Sc Raw Code Paths).
 fold D;assert (Z:forallb (at_record xs D a (fun i=>decode_rank (s 207 i))) (seq 0 (length xs))=
  forallb (at_record xs D a (computed xs D (scan_depth (length xs)))) (seq 0 (length xs))).
 { apply all_equal;intro p;unfold at_record;apply all_equal,T. }
 now rewrite <-Z.
Qed.

Definition all_checks ws bits s (P:prepared ws bits s) h b sp:=
 let xs:=records ws in let k:=RAMScopeLanes.count xs in let D:=file_indices xs k in
 let a:=data_for xs (RAMEraseStorage.value xs) in
 s 5 0=1 /\s 58 0=1 /\RequestDecision.accepts xs k false h b sp (test xs D a (fun i=>decode_rank (s 207 i))).

Theorem checks_exact ws bits s (P:prepared ws bits s) h b sp:
 all_checks ws bits s P h b sp <->
 RecordCodec.aligned ws=true /\exists g (F:file g),CompactRecords.represents (records ws) (encode_file F) /\checked_file F.
Proof.
 rewrite <-raw_check_exact;unfold all_checks,raw_check;rewrite (frame_value _ _ _ P),(scope_value _ _ _ P).
 set (xs:=records ws);destruct (RecordCodec.aligned ws) eqn:Al;cbn [andb];[|split;intros [A _];discriminate].
 destruct (framed Framing.library xs) eqn:Fr;cbn [Nat.b2n];[|split;[intros [A _]|intros [_ A]];discriminate].
 destruct (framed_file_total _ Fr) as [f [Parse Rep]];rewrite Parse,(scoped_flag _ _ Rep (parsed_lexical _ _ Parse)),(file_count _ _ Rep).
 unfold CompactScope.check;rewrite scope_pass_exact;cbn [snd];destruct (scoped_file f) eqn:Sc;cbn [andb Nat.b2n].
 - pose proof (on_scoped ws bits s P f Rep Sc h b sp) as E;fold xs in E;tauto.
 - split;[intros [_ [A _]]|intros [_ A]];discriminate.
Qed.

Lemma active_file ws bits s (P:prepared ws bits s):s 5 0=1->s 58 0=1->
 let xs:=records ws in RecordCodec.aligned ws=true /\exists f,parse xs=Some f /\CompactRecords.represents xs f /\scoped_file f=true.
Proof.
 rewrite (frame_value _ _ _ P),(scope_value _ _ _ P);set (xs:=records ws).
 destruct (RecordCodec.aligned ws) eqn:A;cbn [andb];[|discriminate].
 destruct (framed Framing.library xs) eqn:F;cbn [Nat.b2n];[|discriminate];intros _ V.
 destruct (framed_file_total _ F) as [f [R Rep]];rewrite (scoped_flag _ _ Rep (parsed_lexical _ _ R)) in V.
 split;[reflexivity|exists f;split;[exact R|split;[exact Rep|destruct (scoped_file f);[reflexivity|discriminate V]]]].
Qed.
