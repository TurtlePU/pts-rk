From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode RAMScope RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMScopeFields RAMScopeLanes
 Paths Judgment CompactMachine CompactScope CompactRecords RecordContents RecordRequests RecordDecision FileBindings FileRankDriver RawIntervals OperandArena
 RAMEraseStorage RAMEraseArena PRAMInputBounds PRAMRectExact RAMPathKernel PRAMInputDecision
 TreePlan TreeSpine TreeEncoding TreeScopeBanks TreeRankInputs TreeRequestWords RequestLayout RequestDecision
 PRAMScan PRAMProgram PRAMState RecordCodec FrameDriver PRAMNamedVerifier RAMCompactPreparation MachineRun.
Import ListNotations.
Local Opaque PRAMState.run.

Lemma domains_agree xs k h b sp sp' evaluate:(forall j,j<h->sp j=sp' j)->
 (RequestDecision.accepts xs k true h b sp evaluate<->RequestDecision.accepts xs k true h b sp' evaluate).
Proof.
 intros Eq;assert (Same:forall i,RequestLayout.row true xs k h b sp i=RequestLayout.row true xs k h b sp' i).
 { intro i;unfold RequestLayout.row;destruct (i<?4*length xs);[reflexivity|];destruct (i<?5*length xs);[|reflexivity];
   destruct (Nat.ltb_spec (i-4*length xs) h);[now rewrite Eq by assumption|reflexivity]. }
 split;intros All i I;specialize (All i I);[rewrite <-Same|rewrite Same];exact All.
Qed.
Lemma scratch_file q:let f:=next_entry empty_lib (nest (forward (RAMCode.declarations q)) (RAMCode.proof q)) (target q) in
 let xs:=emit 0 (scratch q) [] in CompactRecords.represents xs f /\source_root true xs.
Proof.
 intros f xs;split;[split;[apply framing_exact,scratch_framed|apply emitted_tags]|];
 exists (nest (forward (RAMCode.declarations q)) (RAMCode.proof q));
 assert (X:placed xs 0 (scratch q)) by (now exists []);
 destruct (children_placed _ _ _ X) as [E [C _]];exact C.
Qed.
Theorem from_scratch {g} (G:context g) e T ws bits s (P:prepared ws bits s):let q:=local_claim (sequent G e T) in
 let xs:=emit 0 (scratch q) [] in let h:=length (forward (RAMCode.declarations q)) in
 records ws=xs->inputs_fit bits xs->TreeScopeBanks.flag xs h=true->s 38 0=h->s 36 0=TreeSpine.position xs 2 h->
 (forall j,j<h->s 37 j=TreeSpine.position xs 2 j)->
 (PRAMState.run (PRAMNamedVerifier.program true (length xs)) s 333 0=1<->Judgment.judgment G e T).
Proof.
 intros q xs h Rows Fit Scope Depth Body Points;
 set (f:=next_entry empty_lib (nest (forward (RAMCode.declarations q)) (RAMCode.proof q)) (target q));set (k:=RAMScopeLanes.count xs);
 set (a:=data_for xs (RAMEraseStorage.value xs));destruct (scratch_file q) as [Rep Root];fold f xs in Rep,Root.
 pose proof (tables _ _ _ P) as IM;pose proof (operands _ _ _ P) as Meta;pose proof (parent_values _ _ _ P) as Par;
 pose proof (ranks _ _ _ P) as R;cbv zeta in R;rewrite Rows in IM,Meta,Par,R;fold k in Meta,R;
 assert (F:format_input true xs f k (s 38 0) [] s) by (unfold format_input;now rewrite Depth).
 destruct (named_controller true xs f k bits [] s Rep Root F Fit IM Meta Par) as [_ [_ [V _]]].
 rewrite V,Depth,Body,(domains_agree xs k h (TreeSpine.position xs 2 h) (s 37) (TreeSpine.position xs 2) _ Points).
 assert (Raw:reads_raw xs a) by (intros p t Y;exact (read_raw_valid _ _ _ Y)).
 exact (checked_tree_rows k G e T s a Raw (array_proofs xs) (proj2 (proj2 (contents_laws xs))) R).
Qed.
