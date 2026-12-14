From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget PairSchedule PRAMScan PRAMProgram PRAMState PRAMNames PRAMTables
 PRAMClosed PRAMViews PRAMRows PRAMPattern PRAMClassifier PRAMClassifyProgram PRAMOperands PRAMRectFirst PRAMRectExact
 PRAMBatch PRAMDirectory PRAMDispatch PRAMMatrixFile PRAMMatrix PRAMExpressions PRAMKernels PRAMRagged
 Framing RecordRequests CompactScope CompactRecords RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMForestDirectory OperandArena RawIntervals FileBindings.
Import ListNotations.

Lemma pattern_placed w top rows sizes s r b:
 memory_image w top rows sizes s ->resident rows (s 222 r) b ->body_words s r (pattern 0 b).
Proof.
 intros [[Token _] [_ Fields]] [base [Bound Local]];set (addr:=s 222 r) in *.
 assert (Root:nth addr (map snd rows) 0=base).
 { rewrite (read_map snd rows (rank_token 0,0)) by (pose proof (MarkedCursor.tree_positive b);lia).
   replace addr with (addr+0) by lia;rewrite <- (nested_read rows (rank_token 0,0) addr (ClosedTarget.size b) 0) by (pose proof (MarkedCursor.tree_positive b);lia).
   rewrite Local;destruct b;reflexivity. }
 assert (View:pattern 0 b=map (local_piece base) (annotated base b)).
 { pose proof (annotation_pattern b base 0) as H;rewrite Nat.add_0_r in H;auto. }
 unfold body_words;fold addr;intros k K;rewrite pattern_size in K;set (pair:=nth (addr+k) rows (rank_token 0,0)).
 assert (Cut:nth k (annotated base b) (rank_token 0,0)=pair) by (rewrite <-Local;apply nested_read;lia).
 exists (fst pair);split.
 - rewrite Token by (unfold section_text;rewrite length_map;lia);unfold section_text;
   replace (rank_token 0) with (fst (rank_token 0,0)) at 1 by reflexivity;now rewrite map_nth.
 - unfold word_at;rewrite View;
   rewrite (nth_indep _ _ (local_piece base (rank_token 0,0))) by (rewrite length_map,annotated_size;assumption).
   rewrite map_nth,Cut,(proj1 (Fields addr ltac:(pose proof (MarkedCursor.tree_positive b);lia))),Root.
   rewrite (proj1 (Fields (addr+k) ltac:(lia))),(read_map snd rows (rank_token 0,0)) by lia;fold pair;now destruct pair.
Qed.
Lemma body_field xs f ec es ep el w top j product:represents xs f->j<entries f->
 nth_error (table xs f) j=Some (Some product)->
 let d:=PRAMDirectory.arena xs f ec es ep el w top in resident (rows d) (body_start product) (codomain product).
Proof.
 intros X J E d.
 unfold table in E;rewrite row_lookup in E by exact J;injection E as R.
 set (D:=declared xs f);fold D in R;pose proof (global_position _ _ X j J) as G;fold D in G.
 assert (Pi:is_pi xs (RecordRequests.statement_pos D j)=true) by (unfold PRAMDirectory.row in R;destruct (is_pi _ _);congruence).
 destruct (identifies_product _ _ _ _ G Pi) as [A [B H]];rewrite H in G;destruct (product_row _ _ _ _ _ G) as [U [V F]];rewrite F in R;injection R as <-.
 assert (Frame:framed_region xs) by (apply (every_record Framing.library),framing_exact,X).
 destruct (raw_target xs ec es ep el w top (table xs f) _ _ Frame V) as (pre&post&front&back&ambient&P&N&T&C&End).
 change (rows d=pre++annotated ambient B++post) in C;cbn [body_start codomain];exists ambient;rewrite C;
 change (raw_address xs (child xs (RecordRequests.statement_pos D j) 1)=length pre) in P;cbn [body_start codomain];change (raw_address xs (ends xs (S (RAMDeclarations.statement_address xs 0 (entries f) j)))=length pre) in P;rewrite P;
 split;[rewrite !length_app,annotated_size;lia|rewrite <-(annotated_size B ambient);apply offset_slice].
Qed.
Definition physical_args q:=
 [atrow q 222 (load 50 (PRAMMatrix.cell 215));atrow q 223 (load 49 (PRAMMatrix.cell 216));atrow q 224 (load 51 (PRAMMatrix.cell 216))].
Lemma physical_args_read q s r:r<q->let z:=semantics (physical_args q) s in
 z 222 r=s 50 (s 215 r) /\z 223 r=s 49 (s 216 r) /\z 224 r=s 51 (s 216 r).
Proof.
 intro R;cbn [physical_args semantics];rewrite !at_other,!at_self by lia;cbn [PRAMMatrix.cell PRAMExpressions.value];repeat rewrite at_other by lia;repeat rewrite at_self by lia;cbn [PRAMMatrix.cell PRAMExpressions.value];repeat rewrite at_other by lia;auto.
Qed.
