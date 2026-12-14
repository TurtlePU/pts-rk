From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations
 Paths Judgment CompactMachine CompactScope CompactRecords RecordRequests RecordDecision FileDecision FileBindings FileClass
 RankLayout RankComputed FileRanks RankCoverage RankComputed HeadInputs TreePlan TreeSpine TreeEncoding TreeScopeInput FileRankDriver ParallelJudgments PRAMScan.
Import ListNotations.

(** The artificial library entry stores an open literal target. Its proof
    field is closed by the relocated products. Only proof products can
    request component ranks, including those in the telescope itself. *)
Lemma scratch_framed q:framed Framing.library (emit 0 (scratch q) [])=true.
Proof. apply framing_exact;exists (0+nodes (scratch q));exact (emit_parses (scratch q) (proj2 (file_form _)) 0 []). Qed.
Lemma scratch_coverage k q a h:let xs:=emit 0 (scratch q) [] in let D:=file_indices xs k in
 length xs<=2^h->scoped_code 0 0 (nest (forward (RAMCode.declarations q)) (RAMCode.proof q))=true->
 reads_raw xs a->reads_proofs xs a->every (relevant xs D a h) 0 (length xs).
Proof.
 intros xs D N Scoped R E;set (c:=nest (forward (RAMCode.declarations q)) (RAMCode.proof q));fold c in Scoped.
 assert (W:placed xs 0 (scratch q)) by (now exists []).
 assert (X:shape (scratch q)) by apply (proj2 (file_form _)).
 assert (F:framed_region xs) by (apply every_record with (k:=Framing.library);apply scratch_framed).
 pose proof (located_child _ _ _ 0 (RAMInput.leaf emptyFile) W eq_refl) as U;
 pose proof (located_child _ _ _ 1 (proof_node c) W eq_refl) as P;
 pose proof (located_child _ _ _ 2 (CompactRecords.raw_node (target q)) W eq_refl) as T.
 assert (S:slots xs (child xs 0 1) []) by (apply (slot_child xs 0 _ 1 [] F X W (no_slots xs) ltac:(cbn;lia))).
 assert (G:holds_global xs D 0 blank_bank) by (intros j J;lia).
 assert (Un:HeadInputs.sources xs [] blank_bank) by (intros [|i] z Z;discriminate).
 pose proof (proof_coverage xs D a h N F R E (fun _=>eq_refl) 0 blank_bank G c _ [] blank_bank P Scoped S Un (no_bindings a)) as C.
 assert (Len:length xs=nodes (scratch q)) by (unfold xs;rewrite emitted_size;cbn;lia).
 rewrite Len,(three xs _ _ _ _ _ _ W);unfold field_checked.
 split;[unfold relevant;rewrite (known_tag _ _ _ W);reflexivity|].
 split;[apply leaf_check;unfold relevant;rewrite (known_tag _ _ _ U);reflexivity|].
 split;[exact C|apply RankCoverage.raw,T].
Qed.
Theorem scratch_rank_words k q a s:let xs:=emit 0 (scratch q) [] in let D:=file_indices xs k in let h:=scan_depth (length xs) in
 scoped_code 0 0 (nest (forward (RAMCode.declarations q)) (RAMCode.proof q))=true->reads_raw xs a->reads_proofs xs a->
 (forall p,S p<=ends xs p<=length xs->s 207 p=optional_word (computed xs D h p))->forall d,
 test xs D a (fun i=>decode_rank (s 207 i)) d=test xs D a (read_rank xs D a) d.
Proof.
 intros xs D h V R E B;pose proof (scratch_coverage k q a h (covers _) V R E) as C;fold xs D in C.
 pose proof (rank_sources _ _ _ _ C) as S;pose proof (source_word xs _ D h s (scratch_framed q) B a) as A;
 intros [];cbn [test];now rewrite ?A,?S.
Qed.
