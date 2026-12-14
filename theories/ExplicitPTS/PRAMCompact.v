From Stdlib Require Import Arith.PeanoNat List Bool Lia setoid_ring.ArithRing.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RAMScopeLanes RAMScopeFields RAMFileLayout RAMParents
  Paths TheoremFile ClosedTarget CompactScope CompactMachine CompactRecords CompactRefinement FileBindings FileClass FileRanks RankCoverage RecordContents
  RecordRequests RecordDecision FieldChecks RAMEraseStorage RawIntervals OperandArena
  PRAMScan PRAMNames PRAMProgram PRAMTables PRAMClassifier PRAMClosed PRAMJobs PRAMBatch PRAMState PRAMPathPair PRAMUse
  PRAMDispatch PRAMFleet PRAMDirectory PRAMInputBounds PRAMFile.
Import ListNotations.

Definition indices xs:=file_indices xs (RAMScopeLanes.count xs).
Definition fs xs:=directory xs (indices xs) (RAMScopeLanes.count xs).
Definition mem xs:=data_for xs (RAMEraseStorage.value xs).
Definition arena xs b:=RAMEraseStorage.arena xs (4+b) (S (length xs)) (fs xs).
Definition threshold (xs:list record):=S (Nat.sqrt (length xs)).
Definition js xs b ranks:=jobs xs (indices xs) (arena xs b) (mem xs) ranks (threshold xs).
Definition ranks_at xs:=FileRanks.computed xs (indices xs) (scan_depth (length xs)).
Definition check xs b:=if frame_bit xs Framing.library && flag xs then
    final_value (js xs b (ranks_at xs))=?1 else false.

Lemma actual_scope xs f b ranks:
 CompactRecords.represents xs f->scoped_file f=true->inputs_fit b xs->
 let tasks:=js xs b ranks in let n:=8*(length xs+1) in
 executable tasks /\consumed tasks<=1540*(n+1)*(scan_depth (n+1)+1) /\
 elapsed tasks<=3040*(scan_depth (n+1)+1) /\
 (final_value tasks=1 <->forallb (at_record xs (indices xs) (mem xs) ranks) (seq 0 (length xs))=true).
Proof.
  intros X V W tasks n;assert (F:framed_region xs) by (apply (every_record Framing.library),framing_exact,X).
  unfold tasks,js,arena,mem,fs,indices;rewrite (file_count _ _ X);fold (declared xs f).
  apply (file_fleet xs f (cells xs) (widths xs) (position xs) (extent xs) (4+b) (S (length xs)) (RAMEraseStorage.value xs) ranks (threshold xs) n X V).
  - apply full_arena;[exact F|exact (origin_file _ _ X)].
  - now apply raw_width.
  - apply arena_size.
  - unfold n;lia.
Qed.
Theorem compact_decision xs b:inputs_fit b xs->
 (check xs b=true<->exists g (F:file g),CompactRecords.represents xs (encode_file F) /\ checked_file F).
Proof.
  intro W;rewrite <-raw_check_exact;unfold check,raw_check;rewrite frame_exact.
  destruct (framed Framing.library xs) eqn:F;[|reflexivity];destruct (framed_file_total _ F) as [f [P X]];rewrite P.
  rewrite (scoped_flag xs f X (parsed_lexical _ _ P));unfold CompactScope.check;rewrite scope_pass_exact;cbn [andb snd].
  destruct (scoped_file f) eqn:Sc;[|reflexivity];rewrite Nat.eqb_eq.
  destruct (actual_scope xs f b (ranks_at xs) X Sc W) as [_ [_ [_ Match]]];rewrite Match.
  unfold ranks_at,indices;rewrite (file_count _ _ X).
  rewrite (file_with_computed_ranks xs (mem xs) f (scan_depth (length xs)) (PRAMScan.covers _) X Sc);
    [reflexivity|intros p t Y;now apply read_raw_valid|apply array_proofs|apply (proj2 (proj2 (contents_laws xs)))].
Qed.

Definition names xs b:=let d:=arena xs b in table_stages (word_bits d) (text d) (Nat.log2 (length (text d))).
Definition scopes xs b:=let d:=arena xs b in scope_stages (high d) (rows d) (Nat.log2 (length (rows d))).
Definition frontiers xs:=history (big_stages (threshold xs) (fs xs)) (classes (fs xs)).
Definition selectors xs:=selector_stage (fs xs) (physical_sites xs) (threshold xs).
Definition cached xs b:=cache (arena xs b) xs (threshold xs).
Definition bill xs b ranks:=work (names xs b)+work (scopes xs b)+work (frontiers xs)+stage_work (selectors xs)+
  fleet_work (cached xs b)+consumed (js xs b ranks).
Definition delay xs b ranks:=span (names xs b)+span (scopes xs b)+span (frontiers xs)+stage_span (selectors xs)+
  fleet_span (cached xs b)+elapsed (js xs b ranks).
Definition legal_parts xs b ranks:=Forall legal_stage (names xs b) /\Forall legal_stage (scopes xs b) /\
   Forall legal_stage (frontiers xs) /\legal_stage (selectors xs) /\Forall (Forall legal_stage) (cached xs b) /\executable (js xs b ranks).
Definition log_budget (n:nat):=scan_depth (8*(n+1)+2).
Lemma reorder a b c d :a*b*(c*d)=a*c*(b*d). Proof. ring. Qed.
Lemma reassociate a b c:a*b*c=a*(b*c). Proof. ring. Qed.
Lemma combine a b c d:a*(b*(c*d))=(a*c)*(b*d). Proof. ring. Qed.
Lemma commute a b c:a*(b*c)=b*(a*c). Proof. ring. Qed.
Lemma twice a b c:a*b*(2*c)=(2*a)*b*c. Proof. ring. Qed.
Lemma sum_six a b c d e f x y z u v w:a<=x->b<=y->c<=z->d<=u->e<=v->f<=w->
 a+b+c+d+e+f<=x+y+z+u+v+w.
Proof. lia. Qed.
Lemma aggregate n h l c:1<=l->l<=l^3->
  8*(n+1)*((56*c+524)*l^3)+320*(n+1)*l+48*(n+1)*l+90*n+
  3*((n+1)*(h+1)*(2300*l))+(28*1000)*(n+1)*l<=(n+1)*(h+1)*((1000*c+60*1000)*l^3).
Proof.
  intros P L;set (p:=(n+1)*(h+1));set (a:=56*c+524).
  assert (M:n+1<=p) by (unfold p;nia).
  assert (N:(n+1)*l<=p*l^3) by (now apply Nat.mul_le_mono).
  assert (Z:n<=p*l^3) by (assert (G:1<=l^3) by lia;nia).
  assert (H:(n+1)*l^3<=p*l^3) by (now apply Nat.mul_le_mono_r).
  assert (K:p*l<=p*l^3) by (now apply Nat.mul_le_mono_l).
  eapply Nat.le_trans with (m:=(8*a+320+48+90+3*2300+28*1000)*(p*l^3)).
  - replace (8*(n+1)*(a*l^3)) with (8*a*((n+1)*l^3)) by apply reorder.
    replace (320*(n+1)*l) with (320*((n+1)*l)) by (symmetry;apply reassociate).
    replace (48*(n+1)*l) with (48*((n+1)*l)) by (symmetry;apply reassociate).
    replace (3*(p*(2300*l))) with ((3*2300)*(p*l)) by (symmetry;apply combine).
    replace (28*1000*(n+1)*l) with ((28*1000)*((n+1)*l)) by (symmetry;apply reassociate).
    rewrite !(Nat.mul_add_distr_r _ _ (p*l^3)).
    apply sum_six;apply Nat.mul_le_mono_l;assumption.
  - replace (p*((1000*c+60*1000)*l^3)) with ((1000*c+60*1000)*(p*l^3)) by apply commute.
    apply Nat.mul_le_mono_r;unfold a;lia.
Qed.
Theorem compact_phases xs f b ranks c:CompactRecords.represents xs f->scoped_file f=true->inputs_fit b xs->
  b<=c*scan_depth (length xs+2)->
  let n:=length xs in let l:=log_budget n in let h:=threshold xs in let rate:=(1000*c+(60*1000))*l^3 in
  legal_parts xs b ranks /\bill xs b ranks<=(n+1)*(h+1)*rate /\delay xs b ranks<=rate.
Proof.
  intros X V Fit CW n l h rate;set (d:=arena xs b);set (m:=length (text d));set (g:=length (fs xs)).
  pose proof (raw_width xs b (fs xs) Fit) as W;change (width_ok d) in W;destruct W as [FT DT].
  pose proof (arena_size xs (4+b) (S (length xs)) (fs xs)) as Bound;change (m<=8*(n+1)) in Bound.
  pose proof (arena_lower xs (4+b) (S (length xs)) (fs xs)) as Lo;change (n<=m) in Lo.
  assert (Len:length (rows d)=m) by (unfold m,text,section_text;now rewrite length_map).
  pose proof (scan_depth_mono (n+2) (m+2) ltac:(lia)) as SM.
  assert (L0:1<=scan_depth (m+2)) by (unfold scan_depth;lia).
  destruct (name_table_pram (4+b) (c+4) (text d) FT ltac:(fold m;fold n in CW;nia)) as [LN [WN [TN _]]];
    fold (names xs b) in LN,WN,TN;fold m in WN,TN.
  destruct (scope_table_pram (high d) (rows d)) as [LS [WS TS]];change (work (scopes xs b)<=40*length (rows d)*(Nat.log2 (length (rows d))+1)) in WS;
  change (span (scopes xs b)<=40*(Nat.log2 (length (rows d))+1)) in TS;rewrite Len in WS,TS.
  destruct (directory_budget xs f X) as [B G].
  assert (ID:fs xs=directory xs (declared xs f) (CompactScope.entries f)).
  { unfold fs,indices,declared;now rewrite (file_count _ _ X). }
  fold n in B,G;rewrite <-ID in B,G.
  assert (Glen:g<=n).
  { unfold g;eapply Nat.le_trans;[|exact B];generalize (fs xs) as ys;intro ys;
    induction ys;[reflexivity|];change (S (length ys)<=1+body_size a+body_mass ys);lia. }
  destruct (big_prefix h (fs xs)) as [_ [LB [WB TB]]];fold g in WB,TB;fold (frontiers xs) in LB,WB,TB.
  destruct (selectors_real (fs xs) (physical_sites xs) h) as [LA [WA [TA _]]];fold (selectors xs) in LA,WA,TA.
  assert (Sites:length (physical_sites xs)=n) by (unfold physical_sites;now rewrite length_map,length_seq).
  rewrite Sites in WA;assert (Layout:PRAMBatch.layout (rows d) (PRAMDispatch.ends d) (fs xs)).
  { unfold d,arena;rewrite ID;apply (directory_layout xs f (cells xs) (widths xs) (position xs) (extent xs) (4+b) (S (length xs)) X V). }
  destruct (compact_pair_batch (word_bits d) (high d) (rows d) (PRAMDispatch.ends d) (fs xs) (physical_sites xs) n
    Layout FT DT B G ltac:(lia)) as [LC [WC TC]];fold h in WC,TC;fold (cached xs b) in LC,WC,TC.
  destruct (actual_scope xs f b ranks X V Fit) as [LF [WF [TF Read]]];fold n in WF,TF.
  assert (D1:scan_depth (m+2)<=l) by (apply scan_depth_mono;unfold l,log_budget;lia).
  assert (D2:scan_depth (8*(n+1)+1)<=l) by (apply scan_depth_mono;lia).
  assert (D3:scan_depth g<=l) by (apply scan_depth_mono;lia).
  assert (D4:scan_depth (n+1)<=l) by (apply scan_depth_mono;lia).
  assert (D5:Nat.log2 m+1<=l) by (pose proof (scan_depth_mono m (m+2) ltac:(lia));unfold scan_depth in *;lia).
  assert (Log: l<=l^3) by (unfold l,log_budget,scan_depth;cbn [Nat.pow];nia).
  assert (Log3: scan_depth (m+2)^3<=l^3) by (now apply Nat.pow_le_mono_l).
  assert (RateN:(56*(c+4)+300)*scan_depth (m+2)^3<=(56*c+524)*l^3) by (apply Nat.mul_le_mono;lia).
  assert (NameW:work (names xs b)<=8*(n+1)*((56*c+524)*l^3)) by (eapply Nat.le_trans;[exact WN|apply Nat.mul_le_mono;assumption]).
  assert (ScopeW:work (scopes xs b)<=320*(n+1)*l) by (eapply Nat.le_trans;[exact WS|apply Nat.mul_le_mono;lia]).
  assert (FrontW:work (frontiers xs)<=48*(n+1)*l) by (eapply Nat.le_trans;[exact WB|replace (48*(n+1)*l) with (24*(n+1)*(2*l)) by apply twice;apply Nat.mul_le_mono;lia]).
  assert (RowsW:fleet_work (cached xs b)<=3*((n+1)*(h+1)*(2300*l))) by
    (eapply Nat.le_trans;[exact WC|repeat apply Nat.mul_le_mono_l;lia]).
  assert (FileW:consumed (js xs b ranks)<=(28*1000)*(n+1)*l) by (eapply Nat.le_trans;[exact WF|];
    replace ((28*1000)*(n+1)*l) with ((14*1000)*(n+1)*(2*l)) by apply twice;apply Nat.mul_le_mono;lia).
  unfold legal_parts,bill,delay;split;[exact (conj LN (conj LS (conj LB (conj LA (conj LC LF)))))|];split.
  - eapply Nat.le_trans;[exact (sum_six _ _ _ _ _ _ _ _ _ _ _ _ NameW ScopeW FrontW WA RowsW FileW)|].
    apply aggregate;[unfold l,log_budget,scan_depth;lia|exact Log].
  - assert (N1:span (names xs b)<=(56*c+524)*l^3) by (eapply Nat.le_trans;[exact TN|exact RateN]).
    assert (N2:span (scopes xs b)<=40*l) by (eapply Nat.le_trans;[exact TS|lia]).
    assert (N3:span (frontiers xs)<=48*l) by (eapply Nat.le_trans;[exact TB|lia]).
    assert (N4:fleet_span (cached xs b)<=2300*l) by (eapply Nat.le_trans;[exact TC|lia]).
    assert (N5:elapsed (js xs b ranks)<=(7*1000)*l) by (eapply Nat.le_trans;[exact TF|lia]).
    eapply Nat.le_trans;[exact (sum_six _ _ _ _ _ _ _ _ _ _ _ _ N1 N2 N3 TA N4 N5)|].
    unfold rate;rewrite !(Nat.mul_add_distr_r _ _ (l^3));clear -Log;assert (1<=l^3) by (unfold l,log_budget,scan_depth;cbn [Nat.pow];nia).
    pose proof (Nat.mul_le_mono_r (56*c) (1000*c) (l^3) ltac:(lia));lia.
Qed.
