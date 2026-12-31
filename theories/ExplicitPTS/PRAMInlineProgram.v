From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals Streaming PRAMScan PRAMNames
  PRAMProgram PRAMTables PRAMClosed PRAMRows PRAMPattern PRAMInline.
Import ListNotations.

Definition literal (c : cell) := match instruction c with inl t=>Some t | inr _=>None end.
Definition body_words cells i := slot_word (literal (nth i cells default_cell)).
Definition depths cells i := snd (nth i cells default_cell).
Definition raw_token cells i := fst (nth i cells default_cell).
Definition raw_word cells i := token_word (raw_token cells i).
Definition raw_mark cells i := marker (raw_token cells i).

Definition input_banks arg cells (target : list token) :=
  let v:=length arg in let nb:=length cells in
  banks (packed nb (body_words cells)
           (packed nb (scan (widths_by_size v cells) (scan_depth nb)) (depths cells)))
    (packed v (raw_word arg) (packed v (raw_mark arg)
      (packed v (depths arg) (tokens_at target)))).

(** Offset -1 is accessed only in the positive index branch. *)
Lemma before_input arg cells target i rho e k :
  eval (input_banks arg cells target) i rho e=k -> k<=length cells ->
  eval (input_banks arg cells target) i rho (local_before (length cells) e)=starts (length arg) cells k.
Proof.
  intros E K; unfold local_before, unshifted; cbn [eval eqE plusE minusE calculate].
  rewrite E; destruct k; [reflexivity|]; cbn [Nat.eqb Nat.b2n input_banks banks].
  rewrite packed_right, packed_left by lia; rewrite Nat.sub_succ, Nat.sub_0_r; reflexivity.
Qed.

Definition compare_target v e := Select (eqE e (unshifted (v+(v+v)) RightBank Lane)) (Const 0) (Const 1).
Definition emit_code nb v :=
  Assign MidReg (minusE Lane (local_before nb (Var LowReg)))
  (Assign KeyReg (ReadAt LeftBank (Var LowReg))
  (Branch (eqE (Var KeyReg) (Const 0))
    (Assign PivotReg (unshifted (nb+nb) LeftBank (Var LowReg))
    (Assign HighReg (unshifted v RightBank (Var MidReg))
    (Publish Lane (compare_target v
      (plusE (ReadAt RightBank (Var MidReg))
        (Select (eqE (Var HighReg) (Const 0)) (Const 0)
          (Select (ltE (minusE (Var HighReg) (Const 1))
                       (unshifted (v+v) RightBank (Var MidReg)))
             (Const 0) (Calc Times (Const 4) (Var PivotReg)))))))))
    (Publish Lane (compare_target v (minusE (Var KeyReg) (Const 1)))))).

Fixpoint owners_code nb fuel tail :=
  match fuel with 0 => tail | S r =>
    Assign MidReg (plusE (Var LowReg) (Half (minusE (Var HighReg) (Var LowReg))))
    (Assign PivotReg (ltE Lane (local_before nb (Var MidReg)))
    (Assign LowReg (Select (Var PivotReg) (Var LowReg) (Var MidReg))
    (Assign HighReg (Select (Var PivotReg) (Var MidReg) (Var HighReg))
      (owners_code nb r tail))))
  end.

Definition build_code nb v := Assign LowReg (Const 0) (Assign HighReg (Const nb)
  (owners_code nb (scan_depth nb) (emit_code nb v))).

Lemma owners_execute arg cells target i r tail rho :
  rho LowReg<=rho HighReg<=length cells ->
  exists final, execute (input_banks arg cells target) i rho (owners_code (length cells) r tail) =
               execute (input_banks arg cells target) i final tail /\
  final LowReg=owner r (starts (length arg) cells) i (rho LowReg) (rho HighReg).
Proof.
  revert rho; induction r; intros rho B; [exists rho; auto|].
  cbn [owners_code execute eval plusE ltE minusE calculate setreg owner].
  set (m:=rho LowReg+(rho HighReg-rho LowReg)/2).
  assert (M : rho LowReg<=m<=rho HighReg).
  { unfold m; pose proof (Nat.div_mod (rho HighReg-rho LowReg) 2 ltac:(lia)); lia. }
  rewrite (before_input arg cells target i (setreg MidReg m rho) (Var MidReg) m eq_refl ltac:(lia)).
  destruct (Nat.ltb_spec i (starts (length arg) cells m)) as [L|L];
    cbn [Nat.b2n Nat.eqb]; set (next:=setreg HighReg _ _).
  - destruct (IHr next ltac:(unfold next; cbn [setreg]; lia)) as (s & E & F);
      exists s; split; auto; rewrite (proj2 (Nat.leb_gt _ _) L); exact F.
  - destruct (IHr next ltac:(unfold next; cbn [setreg]; lia)) as (s & E & F);
      exists s; split; auto; rewrite (proj2 (Nat.leb_le _ _) L); exact F.
Qed.

Lemma packed_field2 c a b d i : i<c ->
  packed c a (packed c b d) (c+i)=b i.
Proof. intro I; now rewrite packed_right, packed_left. Qed.
Lemma packed_field3 c a b d i :
  packed c a (packed c b d) (c+c+i)=d i.
Proof. rewrite <- Nat.add_assoc, !packed_right; reflexivity. Qed.
Lemma packed_field4 c a b d e i :
  packed c a (packed c b (packed c d e)) (c+(c+c)+i)=e i.
Proof. rewrite <- !Nat.add_assoc, !packed_right; reflexivity. Qed.

Definition mismatch arg cells target i :=
  if token_word (generated arg cells i) =? tokens_at target i then 0 else 1.

Lemma emit_correct arg cells target i rho : i<length (flat_map (expansion arg) cells) ->
  rho LowReg=find_body (length arg) cells i ->
  execute (input_banks arg cells target) i rho (emit_code (length cells) (length arg)) =
     (i,mismatch arg cells target i).
Proof.
  intros I O; destruct (owner_in_chunk _ _ _ I) as [K [B E]].
  cbn [emit_code execute eval plusE minusE eqE ltE unshifted compare_target calculate setreg].
  rewrite (before_input arg cells target i rho (Var LowReg) _ O ltac:(lia)),O.
  set (k:=find_body (length arg) cells i) in *.
  cbn [input_banks banks]; rewrite !packed_field4, !packed_field3.
  rewrite !(packed_left (length cells) (body_words cells) _ k K).
  set (q:=i-starts (length arg) cells k).
  assert (F : q<widths_by_size (length arg) cells k).
  { unfold q; rewrite !starts_prefix in B by lia; rewrite starts_prefix by lia;
    change (PRAMScan.prefix (widths_by_size (length arg) cells) k<=i<
      PRAMScan.prefix (widths_by_size (length arg) cells) k + widths_by_size (length arg) cells k) in B; lia. }
  unfold mismatch, generated; fold k q. unfold body_words, literal, widths_by_size in *.
  unfold depths at 1.
  destruct (nth k cells default_cell) as [t h] eqn:KT; destruct t as [r|g|idx|o]; cbn [instruction snd fst slot_word Nat.eqb Nat.b2n].
  all: try solve [rewrite Nat.sub_succ, Nat.sub_0_r; destruct (token_word _ =? _); reflexivity].
  cbn [instruction] in F; destruct (idx ?= h); cbn [slot_word Nat.eqb Nat.b2n] in *.
  all: try solve [rewrite Nat.sub_succ, Nat.sub_0_r; destruct (token_word _ =? _); reflexivity].
  rewrite (packed_field2 (length arg) (raw_word arg) (raw_mark arg) _ q F).
  rewrite (packed_left (length arg) (raw_word arg) _ q F).
  rewrite packed_left by assumption.
  unfold raw_word, raw_mark, raw_token, depths; rewrite ?KT; cbn [snd].
  destruct (nth q arg default_cell) as [[r|g|idx'|o] d]; cbn [lifted fst snd marker Nat.eqb Nat.b2n].
  all: try solve [rewrite Nat.add_0_r; destruct (token_word _ =? _); reflexivity].
  rewrite Nat.sub_succ, Nat.sub_0_r; destruct (idx' <? d); cbn [Nat.b2n Nat.eqb];
    [rewrite Nat.add_0_r|replace (token_word (index_token idx')+4*h) with
      (token_word (index_token (idx'+h))) by (cbn [token_word]; lia)];
    destruct (token_word _ =? _); reflexivity.
Qed.

Definition create_row arg cells target := Stage (length target) (input_banks arg cells target)
  (build_code (length cells) (length arg)) (mismatch arg cells target).

Lemma output_legal arg cells target :
  length target=length (flat_map (expansion arg) cells) -> legal_stage (create_row arg cells target).
Proof.
  intro L; assert (E : forall i, i<length target ->
   write_at (create_row arg cells target) i=(i,mismatch arg cells target i)).
  { intros i I; unfold write_at; cbn [create_row inputs local build_code execute eval].
    edestruct owners_execute as (endreg & -> & O); [cbn [setreg]; lia|].
    apply emit_correct; auto; lia. }
  split; intros; rewrite ?E in * by assumption; cbn [fst snd]; auto.
Qed.

Lemma owner_budget nb fuel tail : budget (owners_code nb fuel tail) <= 40*fuel+budget tail.
Proof.
  induction fuel; cbn [owners_code budget expression_bound plusE minusE ltE eqE local_before
    unshifted Nat.max Nat.add] in *; lia.
Qed.

Definition inline_widths (arg : list cell) cells := Stage (length cells) (banks (body_words cells) empty)
  (width_code (length arg)) (widths_by_size (length arg) cells).

Lemma inline_widths_legal arg cells : legal_stage (inline_widths arg cells).
Proof.
  split; [intros i I; split; auto|intros; exact H1].
  cbn [inline_widths output write_at inputs local width_code execute eval eqE calculate banks fst snd].
  unfold widths_by_size, body_words, literal; destruct (instruction _); reflexivity.
Qed.

Definition decide_row target_len (counts : bank) :=
  Stage 1 (banks counts empty)
   (Publish Lane (eqE (Select (eqE (Const target_len) (Const 0)) (Const 0)
      (ReadAt LeftBank (minusE (Const target_len) (Const 1)))) (Const 0)))
   (fun _ => Nat.b2n (before counts target_len =? 0)).

Lemma decide_row_legal t c : legal_stage (decide_row t c).
Proof.
  split; [intros i I; split; auto|intros; exact H1].
  cbn [decide_row output write_at inputs local execute eval eqE minusE calculate banks fst snd].
  destruct t; [reflexivity|]; cbn [Nat.b2n Nat.eqb before]; now rewrite Nat.sub_succ, Nat.sub_0_r.
Qed.

Definition inline_output arg cells target :=
  let t:=length target in let b:=length cells in
  [create_row arg cells target] ++
  scan_stages (mismatch arg cells target) t (scan_depth t) ++
  [decide_row t (scan (mismatch arg cells target) (scan_depth t))].

Theorem materialize_row arg cells target : length target=length (flat_map (expansion arg) cells) ->
  length cells<=length target ->
  let t:=length target in
  Forall legal_stage (inline_output arg cells target) /\
  work (inline_output arg cells target)<=240*(t+1)*(scan_depth t+1) /\
  span (inline_output arg cells target)<=240*(scan_depth t+1).
Proof.
  intros L B t; unfold inline_output.
  pose proof (scan_costs (mismatch arg cells target) t (scan_depth t)) as [W T]; split.
  - repeat rewrite Forall_app; intuition (auto using Forall_cons, Forall_nil, scan_stages_legal, output_legal, decide_row_legal).
  - rewrite !work_app, !span_app.
    set (a:=create_row arg cells target); set (z:=decide_row _ _); set (ss:=scan_stages _ _ _).
    pose proof (stage_work_bound a) as A; pose proof (stage_span_bound a) as AT.
    pose proof (stage_work_bound z) as Z; pose proof (stage_span_bound z) as ZT.
    cbn [a create_row build_code local lanes budget expression_bound] in A,AT.
    cbn [z decide_row local lanes budget expression_bound eqE minusE Nat.add Nat.max] in Z,ZT.
    pose proof (owner_budget (length cells) (scan_depth (length cells)) (emit_code (length cells) (length arg))) as O.
    cbn [emit_code compare_target eqE plusE ltE minusE local_before unshifted budget expression_bound
          Nat.max Nat.add] in O.
    pose proof (scan_depth_mono _ _ B) as H; fold t in H,W,T,A,AT |- *.
    change (stage_work a+0+(work ss+(stage_work z+0))<=240*(t+1)*(scan_depth t+1) /\
            stage_span a+0+(span ss+(stage_span z+0))<=240*(scan_depth t+1)).
    unfold ss; fold t; nia.
Qed.

Definition scalar flag := Stage 1 (banks empty empty) (Publish Lane (Const flag)) (fun _=>flag).
Lemma scalar_legal flag : legal_stage (scalar flag).
Proof. split; intros; simpl in *; auto. Qed.

Definition extent_stage v cells t :=
  let b:=length cells in let counts:=scan (widths_by_size v cells) (scan_depth b) in
  Stage 1 (banks empty counts) (Publish Lane (eqE (beforeE (Const b)) (Const t)))
    (fun _=>Nat.b2n (starts v cells b =? t)).

Lemma extent_legal v cells t : legal_stage (extent_stage v cells t).
Proof.
  split; [intros i I; split; auto|intros; exact H1].
  cbn [extent_stage write_at inputs local execute eval eqE calculate output fst snd];
    rewrite before_value with (v:=length cells) by reflexivity; reflexivity.
Qed.

Definition preparation arg cells t :=
  let b:=length cells in [pattern_stage 0 cells; inline_widths arg cells] ++
    scan_stages (widths_by_size (length arg) cells) b (scan_depth b) ++ [extent_stage (length arg) cells t].

Lemma prepare_literal cells i : i<length cells ->
  output (pattern_stage 0 cells) i=body_words cells i.
Proof.
  intro I; unfold pattern_stage; cbn [output]; unfold body_words, word_at.
  rewrite (nth_indep (map _ _) _ (local_piece 0 default_cell)) by (rewrite length_map; assumption); rewrite map_nth.
  f_equal. assert (C : forall x : cell, local_piece 0 x = literal x).
  { intros [[r|g|idx|o] h]; unfold local_piece, literal, instruction; simpl fst; simpl snd;
    try reflexivity; rewrite Nat.sub_0_r; now destruct (idx ?= h). }
  apply C.
Qed.

Definition full_inline arg cells target :=
  let t:=length target in let b:=length cells in
  if b<=?t then preparation arg cells t ++
    if starts (length arg) cells b =? t then inline_output arg cells target else []
  else [scalar 0].

Lemma preparation_bounds arg cells t :
  let n:=length cells in
  Forall legal_stage (preparation arg cells t) /\
  work (preparation arg cells t)<=120*(n+1)*(scan_depth n+1) /\
  span (preparation arg cells t)<=120*(scan_depth n+1).
Proof.
  intros n; unfold preparation; cbv zeta.
  pose proof (scan_costs (widths_by_size (length arg) cells) n (scan_depth n)) as [W T]; split.
  - repeat rewrite Forall_app; intuition (auto using Forall_cons, Forall_nil, scan_stages_legal,
       pattern_legal, inline_widths_legal, extent_legal).
  - rewrite !work_app, !span_app.
    set (a:=pattern_stage 0 cells); set (b:=inline_widths arg cells); set (c:=extent_stage (length arg) cells t).
    pose proof (stage_work_bound a) as A; pose proof (stage_span_bound a) as AT.
    pose proof (stage_work_bound b) as B; pose proof (stage_span_bound b) as BT.
    pose proof (stage_work_bound c) as C; pose proof (stage_span_bound c) as CT.
    cbn [a b c pattern_stage inline_widths extent_stage pattern_program width_code unshifted beforeE
      local lanes budget expression_bound plusE minusE eqE ltE Nat.max Nat.add] in A,AT,B,BT,C,CT.
    fold n in A,B; fold n.
    change (stage_work a+(stage_work b+0)+(work (scan_stages (widths_by_size (length arg) cells) n (scan_depth n))+
      (stage_work c+0))<=120*(n+1)*(scan_depth n+1) /\
      stage_span a+(stage_span b+0)+(span (scan_stages (widths_by_size (length arg) cells) n (scan_depth n))+
      (stage_span c+0))<=120*(scan_depth n+1)).
    set (r:=scan_depth n) in *.
    rewrite (Nat.mul_add_distr_l (120*(n+1)) r 1).
    replace (120*(n+1)*r) with (120*(n*r)+120*r) by nia.
    replace (16*n*r) with (16*(n*r)) in W by nia.
    change (stage_work b<=n*8) in B; lia.
Qed.

Lemma reduced_verdict arg cells target :
  length cells<=length target -> starts (length arg) cells (length cells)=length target ->
  output (decide_row (length target) (scan (mismatch arg cells target) (scan_depth (length target)))) 0 =
  Nat.b2n (generated_eq arg cells target).
Proof.
  intros B L; unfold generated_eq; rewrite (proj2 (Nat.leb_le _ _) B), L, Nat.eqb_refl; cbn [andb].
  cbn [decide_row output]; rewrite scan_exclusive by lia.
  apply f_equal, Bool.eq_true_iff_eq.
  rewrite Nat.eqb_eq, all_bits; change (PRAMScan.prefix (indicator_zero (fun j =>
     token_word (generated arg cells j) =? tokens_at target j)) (length target)=0 <-> _)
     || change (PRAMScan.prefix (indicator_zero (fun j => token_word (generated arg cells j) =? tokens_at target j))
       (length target)=0 <-> forall j, j<length target -> (token_word (generated arg cells j) =? tokens_at target j)=true).
  apply bad_sum_zero.
Qed.

Theorem inline_machine arg cells target :
  let t:=length target in let trace:=full_inline arg cells target in
  Forall legal_stage trace /\ work trace <= 360*(t+1)*(scan_depth t+1) /\
  span trace<=360*(scan_depth t+1) /\
  exists s, In s trace /\ output s 0=Nat.b2n (generated_eq arg cells target).
Proof.
  intros t trace; unfold trace, full_inline; fold t; set (b:=length cells).
  destruct (Nat.leb_spec b t) as [B|B].
  - destruct (preparation_bounds arg cells t) as [P [W T]]; fold b in W,T.
    pose proof (scan_depth_mono b t B) as H.
    destruct (Nat.eqb_spec (starts (length arg) cells b) t) as [L|M].
    + pose proof L as S; unfold b in S; rewrite total_extent in S.
      destruct (materialize_row arg cells target (eq_sym S) B) as [Q [Y Z]]; fold t in Y,Z.
      split; [now apply Forall_app|]; rewrite work_app, span_app; split; [nia|]; split; [lia|].
      eexists; split; [apply in_or_app; right; unfold inline_output; apply in_or_app; right;
        apply in_or_app; right; simpl; left; reflexivity|]; apply reduced_verdict; assumption.
    + rewrite app_nil_r; split; [exact P|]; split; [nia|]; split; [lia|].
      exists (extent_stage (length arg) cells t); split.
      * unfold preparation; apply in_or_app; right; apply in_or_app; right; simpl; auto.
      * cbn [extent_stage output]; unfold generated_eq; fold b t.
        change (Nat.b2n (starts (length arg) cells b =? t)=Nat.b2n (((b<=?t) && (starts (length arg) cells b=?t)) &&
          forallb (fun j => token_word (generated arg cells j) =? tokens_at target j) (seq 0 t))).
        rewrite (proj2 (Nat.eqb_neq _ _) M), andb_false_r; reflexivity.
  - split; [constructor; [apply scalar_legal|constructor]|].
    pose proof (stage_work_bound (scalar 0)) as Q; pose proof (stage_span_bound (scalar 0)) as R.
    change (stage_work (scalar 0)<=1*3) in Q; change (stage_span (scalar 0)<=3) in R.
    split; [change (stage_work (scalar 0)+0<=360*(t+1)*(scan_depth t+1)); nia|].
    split; [change (stage_span (scalar 0)+0<=360*(scan_depth t+1)); lia|].
    exists (scalar 0); split; [simpl; auto|]; unfold generated_eq; fold t. change (0=Nat.b2n (((b<=?t) && (starts (length arg) cells b=?t)) &&
      forallb (fun j => token_word (generated arg cells j) =? tokens_at target j) (seq 0 t))).
    rewrite (proj2 (Nat.leb_gt _ _) B); reflexivity.
Qed.

Corollary inline_term_pram b v T :
  let trace:=full_inline (annotate 0 v) (annotate 0 b) (Intervals.prefix T) in
  Forall legal_stage trace /\ work trace<=360*(size T+1)*(scan_depth (size T)+1) /\
  span trace<=360*(scan_depth (size T)+1) /\
  exists s, In s trace /\ (output s 0=1 <-> substitute 0 v b=T).
Proof.
  intros trace; destruct (inline_machine (annotate 0 v) (annotate 0 b) (Intervals.prefix T)) as (F&W&S&s&I&E).
  fold trace in * || fold trace in F,W,S,I; rewrite prefix_length in W,S.
  repeat apply conj; try assumption; exists s; split; auto; rewrite E, <- inline_open.
  now destruct (generated_eq _ _ _).
Qed.
