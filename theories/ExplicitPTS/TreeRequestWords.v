From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode RAMScope RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMAncestors RAMDeclarations
 Paths Judgment CompactMachine CompactScope CompactRecords RecordRequests RecordDecision FileDecision FileBindings FieldChecks RankLayout FileRanks RankCoverage RankComputed
 TreePlan TreeSpine TreeEncoding TreeOffsets TreeRankInputs FileRankDriver ParallelJudgments PRAMScan RequestLayout RequestDecision.
Import ListNotations.

Lemma addresses q:let xs:=emit 0 (scratch q) [] in let ds:=forward (RAMCode.declarations q) in
 child xs 0 1=2 /\child xs 0 2=ends xs 2 /\2<=ends xs 2<=length xs /\length ds<=length xs.
Proof.
 intros xs ds;set (c:=nest ds (RAMCode.proof q));assert (W:placed xs 0 (scratch q)) by (now exists []).
 pose proof (located_child _ _ _ 0 (RAMInput.leaf emptyFile) W eq_refl) as U;
 assert (One:ends xs 1=2) by (apply (located_end _ _ _ U)).
 pose proof (located_child _ _ _ 1 (proof_node c) W eq_refl) as P;
 change (placed xs (ends xs 1) (proof_node c)) in P;rewrite One in P.
 pose proof (located_end _ _ _ P) as End;pose proof (located_size _ _ _ P) as B;
 unfold c in B;rewrite nested_extent in B;unfold c in End;rewrite nested_extent in End.
 split;[exact One|split;[change (ends xs (ends xs 1)=ends xs 2);now rewrite One|lia]].
Qed.
Theorem checked_tree_rows k {n} (G:context n) e T s a:let q:=local_claim (sequent G e T) in
 let xs:=emit 0 (scratch q) [] in let h:=length (forward (RAMCode.declarations q)) in let D:=file_indices xs k in
 reads_raw xs a->reads_proofs xs a->reads_paths xs a->
 (forall p,S p<=ends xs p<=length xs->s 207 p=optional_word (computed xs D (scan_depth (length xs)) p))->
 let test_word:=test xs D a (fun i=>decode_rank (s 207 i)) in
 accepts xs k true h (TreeSpine.position xs 2 h) (TreeSpine.position xs 2) test_word <->Judgment.judgment G e T.
Proof.
 intros q xs h D R E P Rank test_word;destruct (addresses q) as [Two [Target [Range H]]];fold xs h in Two,Target,Range,H.
 assert (Scope:scoped_code 0 0 (nest (forward (RAMCode.declarations q)) (RAMCode.proof q))=true) by
  (apply (scope_nested _ _ G eq_refl);apply scope_local).
 pose proof (scratch_rank_words k q a s Scope R E Rank) as Code;fold xs D test_word in Code.
 rewrite <-(scratch_decision_at k G e T a R E P);fold q xs;unfold spine_at;fold h D;rewrite Two,Target.
 unfold accepts;assert (Same:forall opt,bit test_word opt=bit (test xs D a (read_rank xs D a)) opt) by (intros [r|];cbn [bit];auto).
 set (ghost:=test xs D a (read_rank xs D a));fold ghost in Same.
 set (body:=TreeSpine.position xs 2 h);set (sp:=TreeSpine.position xs 2).
 rewrite (tree_rows xs k h body sp test_word H Range).
 unfold TreeSpine.physical,rank_bits,result_bit,own,FieldChecks.physical_bit,at_record;rewrite !andb_true_iff;fold D ghost body sp.
 assert (Rec:forall p,forallb test_word (at_node xs (file_indices xs k) p)=forallb ghost (at_node xs D p)) by (intro;apply all_equal;exact Code).
 assert (Ranks:forall j,test_word (sort_test (S (sp j)))=ghost (sort_test (child xs (sp j) 0))) by (intro;apply Code).
 rewrite (all_equal _ _ _ Rec),(all_equal _ _ _ Ranks),Code;tauto.
Qed.
