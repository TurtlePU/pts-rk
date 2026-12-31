From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMScopeFields RAMParents
 RAMEraseRegion RAMErasePacking RAMEraseWords RAMEraseStorage RawIntervals OperandArena CompactRecords RecordRequests ClosedTarget Intervals Streaming BlockNames
 PRAMNames PRAMTables PRAMClassifier PRAMClosed PRAMOperands PRAMRectExact PRAMChecks PRAMViews PRAMAtomic PRAMPackedOpen
 PRAMMarkIndex PRAMStepMark PRAMWords PRAMWordEval PRAMDispatch PRAMProgram PRAMState.
Import ListNotations.

Definition source_base rows (s:store) code t:=
 (exists k,code=2*k+1 /\t=rank k) \/(exists p,code=2*p /\resident rows p t /\width_index s p t).
Lemma source_physical rows s code t:source_base rows s code t->physical (section_text rows) s code t.
Proof. intros [I|[a [C [R W]]]];[left;exact I|right;exists a;split;auto;split;[now apply width_root|apply resident_placed,R]]. Qed.
Lemma source_natural w h rows sizes s code t:memory_image w h rows sizes s->source_base rows s code t->natural_base s code t.
Proof. intros M [[k [-> ->]]|[a [-> [R W]]]];[apply immediate_base|eapply resident_base;eauto using width_root]. Qed.
Lemma indexed_resident d operand t:indexed_target d operand t->resident (rows d) (ptr d operand) t.
Proof. intros (pre&post&front&back&h&At&Len&Start&Cells&Widths);exists h;rewrite At,Cells;split;[rewrite !length_app,annotated_size;lia|rewrite <-(annotated_size t h);apply offset_slice]. Qed.
Lemma raw_default xs ec es ep el w top cat p:raw_address xs p=length xs->
 indexed_target (arena_for xs ec es ep el w top cat) (raw_at p) (rank 0).
Proof. intro P;exists (map (RawIntervals.cell xs) (seq 0 (length xs))),ec,(map (span_at xs) (seq 0 (length xs))),es,0;
 cbn [arena_for ptr rows count PRAMDispatch.ends pointer OperandArena.width_at];unfold raw_cells,raw_sizes,raw_count;rewrite P,Nat.eqb_refl,!length_map,!length_seq,<-!app_assoc;auto. Qed.
Lemma raw_index xs ec es ep el w top cat p:framed_region xs->physical_tree xs->
 indexed_target (arena_for xs ec es ep el w top cat) (raw_at p) (RawIntervals.read_raw xs p).
Proof. intros F T;destruct (raw_address_cases _ p T) as [[v [X A]]|D];[rewrite (read_raw_valid _ _ _ X);now apply raw_target|];
 unfold RawIntervals.read_raw;rewrite D,Nat.eqb_refl;apply raw_default,D. Qed.
Lemma erased_index xs w top cat p:framed_region xs->physical_tree xs->
 indexed_target (RAMEraseStorage.arena xs w top cat) (erased_at p) (RAMEraseStorage.value xs p).
Proof.
 intros F T;set (prefix0:=raw_cells xs);set (width0:=raw_sizes xs);assert (Align:length width0=length prefix0) by
  (unfold width0,prefix0,raw_sizes,raw_cells;now rewrite !length_app,!length_map).
 assert (Start:length prefix0=S (length xs)) by apply OperandArena.prefix_size;
 destruct (valid xs p) eqn:V.
 - destruct (address_x xs p T V) as [x [A [X K]]];destruct (placed_interval xs p x F T A K X) as (pre&post&front&back&P&B&D&C&W);
   rewrite (place_value _ _ _ A X K);exists (prefix0++pre),post,(width0++front),back,(current_h xs p);
   unfold RAMEraseStorage.arena,arena_for;cbn [ptr rows count PRAMDispatch.ends pointer OperandArena.width_at];fold prefix0 width0;
   rewrite P,B,C,W,!length_app,Align,Start,<-!app_assoc;auto.
 - unfold RAMEraseStorage.value;rewrite V;exists (prefix0++cell_data xs),(repeat (rank_token 0,0) (padding xs)),
   (width0++blocks xs (width_packet xs) 0 (capacity xs)),(repeat 1 (padding xs)),0;
   unfold RAMEraseStorage.arena,arena_for;cbn [ptr rows count PRAMDispatch.ends pointer OperandArena.width_at];fold prefix0 width0;
   unfold extent,position,prefix_at;rewrite V,offsets_length,!length_app,aligns,Align,Start;unfold cells,widths,cell_data;rewrite <-!app_assoc;auto.
Qed.
Theorem file_bases xs w top cat s:framed_region xs->physical_tree xs->let d:=RAMEraseStorage.arena xs w top cat in
 let a:=data_for xs (RAMEraseStorage.value xs) in memory_image w top (rows d) (PRAMDispatch.ends d) s->
 forall x,source_base (rows d) s (encode (ptr d) x) (RecordRequests.fetch a x).
Proof. intros F T d a M [p|p|k];[| |left;exists k;auto].
 - pose proof (raw_index xs (cells xs) (widths xs) (position xs) (extent xs) w top cat p F T) as I;
   change (indexed_target d (raw_at p) (RecordRequests.fetch a (raw_at p))) in I;right;exists (ptr d (raw_at p));split;[reflexivity|];
   split;[apply (indexed_resident _ _ _ I)|eapply physical_widths;eassumption].
 - pose proof (erased_index xs w top cat p F T) as I;change (indexed_target d (erased_at p) (RecordRequests.fetch a (erased_at p))) in I;
   right;exists (ptr d (erased_at p));split;[reflexivity|];split;[apply (indexed_resident _ _ _ I)|eapply physical_widths;eassumption].
Qed.
