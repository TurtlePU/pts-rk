From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals PRAMScan PRAMNames PRAMProgram
  PRAMTables PRAMViews PRAMClosed PRAMCompare PRAMRows PRAMPattern PRAMClassifier PRAMInline PRAMInlineProgram.
Import ListNotations.

(** Three fields suffice for the reusable answer. Field zero is a tag.
    The two remaining fields locate the candidate in the shared file. *)
Definition field (a : verdict) i :=
  match a with Reject=>0 | Independent=>if i=?0 then 1 else 0
  | Candidate pos len=>match i with 0=>2 | 1=>pos | S (S _)=>len end end.

Definition write_answer (tag pos len : nat) flag :=
  Stage 3 (banks (fun _=>Nat.b2n flag) empty)
    (Publish Lane (Select (ReadAt LeftBank (Const 0))
      (Select (eqE Lane (Const 0)) (Const tag)
         (Select (eqE Lane (Const 1)) (Const pos) (Const len))) (Const 0)))
    (fun i=>if flag then if i=?0 then tag else if i=?1 then pos else len else 0).

Lemma write_legal tag pos len flag : legal_stage (write_answer tag pos len flag).
Proof.
  split; [intros i I; split; auto|intros; exact H1].
  cbn [write_answer output write_at local inputs execute eval eqE calculate banks fst snd].
  destruct flag,(i=?0),(i=?1); reflexivity.
Qed.

Definition classify_pack answer :=
  match answer with
  | Reject=>write_answer 0 0 0 false | Independent=>write_answer 1 0 0 true
  | Candidate pos len=>write_answer 2 pos len true end.

Definition check_chosen w text target t atp v ps tag pos len :=
  row_stages w text target t atp v ps ++ [write_answer tag pos len (row_check w text target t atp v ps)].

Lemma chosen_bounds w text target t atp v ps tag pos len : PRAMNames.fits w text ->
  let b:=length ps in let ss:=check_chosen w text target t atp v ps tag pos len in
  Forall legal_stage ss /\ work ss<=250*(b+1)*(scan_depth b+1) /\ span ss<=250*(scan_depth b+1).
Proof.
  intros F b ss; destruct (row_pram w text target t atp v ps F) as [L [W T]]; fold b in W,T.
  unfold ss,check_chosen; split; [apply Forall_app; split; auto; constructor; [apply write_legal|constructor]|].
  rewrite work_app, span_app; set (s:=write_answer _ _ _ _).
  change (work (row_stages w text target t atp v ps)+(stage_work s+0)<=250*(b+1)*(scan_depth b+1) /\
          span (row_stages w text target t atp v ps)+(stage_span s+0)<=250*(scan_depth b+1)).
  pose proof (stage_work_bound s) as Q; pose proof (stage_span_bound s) as R.
  cbn [s write_answer lanes local budget expression_bound eqE Nat.max Nat.add] in Q,R; nia.
Qed.

(** The candidate metadata is read once per row. The minimum-level cell
    bank stores all power-of-two intervals; its row stride is n. *)
Definition scope_bank top levels a := let n:=length levels in minimum top levels (a/n) (a mod n).
Lemma scope_read top levels h i : i<length levels ->
  scope_bank top levels (h*length levels+i)=minimum top levels h i.
Proof.
  intros I; unfold scope_bank; set (n:=length levels); fold n in I; replace (h*n+i) with (i+h*n) by lia.
  rewrite Nat.div_add by lia; rewrite Nat.Div0.mod_add,Nat.div_small,Nat.mod_small by lia; reflexivity.
Qed.

Definition loc_stage n t p := Stage 1 (banks empty empty)
  (Publish Lane (Select (eqE (Const p) (Const n)) (Const 1)
                  (Select (ltE (Const p) (Const t)) (Const 2) (Const 0))))
  (fun _=>if p=?n then 1 else if p<?t then 2 else 0).

Lemma loc_legal n t p : legal_stage (loc_stage n t p).
Proof.
  split; [intros i I; split; auto|intros; exact H1].
  cbn [loc_stage write_at inputs local output execute eval eqE ltE calculate fst snd].
  destruct (p=?n),(p<?t); reflexivity.
Qed.

Definition metadata (rows : list (token*nat)) ends atp := Stage 2 (banks (array ends) (array (map snd rows)))
  (Publish Lane (Select (eqE Lane (Const 0)) (ReadAt LeftBank (Const atp)) (ReadAt RightBank (Const atp))))
  (fun i=>if i=?0 then nth atp ends 0 else nth atp (map snd rows) 0).
Lemma metadata_legal rows ends atp : legal_stage (metadata rows ends atp).
Proof.
  split; [intros i I; split; auto|intros; exact H1].
  cbn [metadata inputs output write_at local execute eval eqE calculate fst snd banks];
    destruct (i=?0); reflexivity.
Qed.

Definition closed_flag top levels atp len depth :=
  let n:=length levels in let h:=Nat.log2 len in let d:=len-2^h in
  Stage 1 (banks (scope_bank top levels) empty)
    (Publish Lane (ltE (Const depth)
       (minE (name_at n h atp) (name_at n h (atp+d)))))
    (fun _=>Nat.b2n (depth <? range_min top levels atp len)).

Lemma closure_legal top levels atp len d :
  0<len -> atp+len<=length levels -> legal_stage (closed_flag top levels atp len d).
Proof.
  intros L B; split; [intros i I; split; auto|intros; exact H1].
  cbn [closed_flag inputs output write_at local execute eval ltE minE name_at plusE calculate fst snd banks].
  pose proof (Nat.log2_spec len L); pose proof (Nat.pow_nonzero 2 (Nat.log2 len) ltac:(lia)).
  rewrite !scope_read by lia; unfold range_min; destruct (Nat.ltb_spec (minimum top levels (Nat.log2 len) atp) (minimum top levels (Nat.log2 len) (atp+(len-2^Nat.log2 len))));
    cbn [Nat.eqb Nat.b2n]; rewrite ?Nat.min_l,?Nat.min_r by lia; reflexivity.
Qed.

Definition after_position w top rows ends base t ps :=
  let p:=candidate_pos ps in let b:=length ps in let text:=section_text rows in
  loc_stage b t p ::
  if p=?b then check_chosen w text base t base t ps 1 0 0
  else if p<?t then
    let atp:=base+p in let v:=nth atp ends 0 in let d:=nth atp (map snd rows) 0 in
    let lev:=map (binder_level top) rows in
    metadata rows ends atp :: closed_flag top lev atp v d ::
    if d <? range_min top lev atp v then check_chosen w text base t atp v ps 2 atp v
    else [classify_pack Reject]
  else [classify_pack Reject].

Definition indices_valid (rows : list (token*nat)) ends base t :=
  forall p, p<t -> 0<nth (base+p) ends 0 /\ base+p+nth (base+p) ends 0<=length rows.

Lemma subtree_index_valid pre post T d front back : length front=length pre ->
  indices_valid (pre++annotated d T++post) (front++sizes T++back) (length pre) (size T).
Proof.
  intros L p I; pose proof (subtree_arrays T d p) as A; destruct (subtree T p) as [v|]; [|lia].
  destruct A as (u & z & k & A & U & S).
  replace (length pre+p) with (length front+p) at 1 3 by lia.
  rewrite !interval_read by (rewrite sizes_length; lia); rewrite S.
  split; [destruct v; simpl; lia|rewrite A,!length_app,annotated_size; lia].
Qed.

Lemma static_bound s n k : lanes s<=n -> budget (local s)<=k ->
  stage_work s<=n*k /\ stage_span s<=k.
Proof. intros L B; pose proof (stage_work_bound s); pose proof (stage_span_bound s); nia. Qed.

Lemma control_charges n t p rows ends atp top levels len d :
  forall s, In s [loc_stage n t p;metadata rows ends atp;closed_flag top levels atp len d;classify_pack Reject] ->
  stage_work s<=200 /\ stage_span s<=200.
Proof.
  intros s I; repeat destruct I as [<-|I]; try contradiction.
  all: match goal with |- stage_work ?s<=_ /\ _ =>
    pose proof (static_bound s 4 50) as C;
    assert (L : lanes s<=4) by (cbn [loc_stage metadata closed_flag classify_pack write_answer lanes];lia);
    assert (B : budget (local s)<=50) by
      (cbn [loc_stage metadata closed_flag classify_pack write_answer local budget expression_bound
       minE name_at plusE eqE ltE Nat.add Nat.max]; lia); specialize (C L B); lia end.
Qed.

Definition delivers ss answer := exists s, In s ss /\ forall i, i<3 -> output s i=field answer i.
Lemma delivers_cons s ss a : delivers ss a -> delivers (s::ss) a.
Proof. intros (t&I&E); exists t; split; [right; assumption|assumption]. Qed.
Lemma delivers_app ss xs a : delivers xs a -> delivers (ss++xs) a.
Proof. intros (s&I&E); exists s; split; [apply in_or_app; auto|assumption]. Qed.
Lemma delivers_reject : delivers [classify_pack Reject] Reject.
Proof. exists (classify_pack Reject); split; [simpl; auto|reflexivity]. Qed.
Lemma emits_chosen w text target t atp v ps tag pos len :
  let ok:=row_check w text target t atp v ps in
  exists s, In s (check_chosen w text target t atp v ps tag pos len) /\
  forall i, output s i=if ok then if i=?0 then tag else if i=?1 then pos else len else 0.
Proof.
  intro ok; exists (write_answer tag pos len ok); split; [unfold check_chosen; apply in_or_app; right; simpl; auto|reflexivity].
Qed.

Lemma after_realized w top rows ends base t ps :
  PRAMNames.fits w (section_text rows) -> indices_valid rows ends base t ->
  let tr:=after_position w top rows ends base t ps in let b:=length ps in
  Forall legal_stage tr /\ work tr<=1050*(b+1)*(scan_depth b+1) /\ span tr<=1050*(scan_depth b+1) /\
  delivers tr (classify_ranges w top rows ends base t ps).
Proof.
  intros F V tr b; unfold tr, after_position, classify_ranges; fold b.
  set (p:=candidate_pos ps); set (text:=section_text rows).
  set (atp:=base+p); set (v:=nth atp ends 0); set (d:=nth atp (map snd rows) 0).
  set (lev:=map (binder_level top) rows).
  pose proof (control_charges b t p rows ends atp top lev v d) as Costs.
  assert (A:=Costs _ (or_introl eq_refl)); assert (B:=Costs _ (or_intror (or_introl eq_refl))).
  assert (C:=Costs _ (or_intror (or_intror (or_introl eq_refl)))).
  assert (D:=Costs _ (or_intror (or_intror (or_intror (or_introl eq_refl))))).
  destruct (p=?b).
  - destruct (chosen_bounds w text base t base t ps 1 0 0 F) as [L [W T]]; fold b in W,T.
    split; [constructor; auto using loc_legal|].
    split; [rewrite work_cons; nia|]; split; [rewrite span_cons; lia|]. apply delivers_cons.
    destruct (emits_chosen w text base t base t ps 1 0 0) as [s [I E]]; exists s; split; [exact I|].
    intros i _; rewrite E; destruct (row_check _ _ _ _ _ _ _),i as [|[|i]]; reflexivity.
  - destruct (Nat.ltb_spec p t) as [P|P].
    + destruct (V p P) as [VP VB]; fold atp v in VP,VB.
      assert (OK : legal_stage (closed_flag top lev atp v d)) by (apply closure_legal; [assumption|unfold lev;rewrite length_map;assumption]).
      destruct (d <? range_min top lev atp v).
      * destruct (chosen_bounds w text base t atp v ps 2 atp v F) as [L [W T]]; fold b in W,T.
        split; [constructor; [apply loc_legal|constructor; [apply metadata_legal|constructor; [exact OK|exact L]]]|].
        split; [rewrite !work_cons; nia|]. split; [rewrite !span_cons; lia|].
        do 3 apply delivers_cons; destruct (emits_chosen w text base t atp v ps 2 atp v) as [s [I E]].
        exists s; split; [exact I|]; intros i _; rewrite E; destruct (row_check _ _ _ _ _ _ _),i as [|[|i]]; reflexivity.
      * split; [repeat first [apply Forall_cons|apply Forall_nil|assumption|apply loc_legal|apply metadata_legal|apply write_legal]|].
        split; [rewrite !work_cons; change (work []) with 0; nia|]; split; [rewrite !span_cons; change (span []) with 0; lia|].
        apply delivers_cons,delivers_cons,delivers_cons,delivers_reject.
    + split; [repeat first [apply Forall_cons|apply Forall_nil|apply loc_legal|apply write_legal]|].
      split; [rewrite !work_cons; change (work []) with 0; nia|]; split; [rewrite !span_cons; change (span []) with 0; lia|].
      apply delivers_cons,delivers_reject.
Qed.

Definition classify_stages w top rows ends base t root xs :=
  let ps:=map (local_piece root) xs in
  if length xs<=?t then position_stages root xs++after_position w top rows ends base t ps
  else [classify_pack Reject].

Theorem pair_program w top pre post front back d T root b :
  let rows:=pre++annotated d T++post in let text:=section_text rows in
  length front=length pre -> PRAMNames.fits w text -> Forall (fun x=>snd x<top) rows -> closed 0 T ->
  let n:=size b in let tr:=classify_stages w top rows (front++sizes T++back) (length pre) (size T) root (annotated root b) in
  Forall legal_stage tr /\ work tr<=1150*(n+1)*(scan_depth n+1) /\ span tr<=1150*(scan_depth n+1) /\
  delivers tr (lower (length pre) (classify b T)).
Proof.
  intros rows text L F D CT n tr; unfold tr,classify_stages; rewrite annotated_size; fold n.
  set (xs:=annotated root b).
  assert (Pattern : map (local_piece root) xs=pattern 0 b).
  { unfold xs; rewrite <- (Nat.add_0_r root) at 2; apply annotation_pattern. }
  destruct (Nat.leb_spec n (size T)) as [S|B].
  - rewrite Pattern; destruct (first_hole_pram root b) as [PL [PW [PD _]]]; fold xs n in PL,PW,PD.
    pose proof (subtree_index_valid pre post T d front back L) as V.
    destruct (after_realized w top rows (front++sizes T++back) (length pre) (size T) (pattern 0 b) F V) as (AL&AW&AT&Out).
    rewrite pattern_size in AW,AT; fold n in AW,AT. split; [now apply Forall_app|].
    rewrite work_app,span_app; split; [nia|]; split; [lia|].
    apply delivers_app; rewrite (ranges_classify _ _ _ _ _ _ _ _ _ L F D CT) in Out; exact Out.
  - assert (No : forall v, substitute 0 v b<>T).
    { intros v E; pose proof (expanded_at_least (Streaming.annotate 0 v) (Streaming.annotate 0 b)
       ltac:(destruct v; simpl; lia)) as LB; rewrite Streaming.substitution_stream,E,Intervals.prefix_length in LB.
      change (length (annotated 0 b)<=size T) in LB; rewrite annotated_size in LB; unfold n in B; lia. }
    assert (C : classify b T=never).
    { destruct (one_test_per_pair b T CT) as [H _]; destruct (classify b T); auto.
      - exfalso; apply (No (rank 0)), H; exact I.
      - exfalso; apply (No value), H; reflexivity. }
    rewrite C; split; [constructor; [apply write_legal|constructor]|].
    pose proof (static_bound (classify_pack Reject) 3 30 ltac:(simpl;lia) ltac:(simpl;lia)) as K.
    split; [rewrite !work_cons; change (work []) with 0; nia|]; split; [rewrite !span_cons; change (span []) with 0; lia|exact delivers_reject].
Qed.
