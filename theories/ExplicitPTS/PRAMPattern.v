From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals PairSchedule
  PRAMScan PRAMNames PRAMProgram PRAMTables PRAMClosed PRAMRows.
Import ListNotations.

Definition local_piece root (entry : token*nat) :=
  match fst entry with
  | index_token k => match k ?= snd entry-root with
    | Eq => None | Lt => Some (index_token k) | Gt => Some (index_token (pred k)) end
  | t => Some t
  end.

Lemma annotation_pattern b root k :
  map (local_piece root) (annotated (root+k) b) = pattern k b.
Proof.
  revert k; induction b as [r|g|idx|o a IH b J]; intro k; cbn [annotated pattern map local_piece fst snd].
  - reflexivity.
  - reflexivity.
  - replace (root+k-root) with k by lia; now destruct (idx ?= k).
  - rewrite map_app, IH; replace (under o (root+k)) with (root+under o k) by (destruct o; simpl; lia).
    now rewrite J.
Qed.

Definition pattern_program n base :=
  Assign KeyReg (ReadAt LeftBank Lane)
  (Assign PivotReg (unshifted n LeftBank Lane)
  (Assign MidReg (minusE (ReadAt RightBank Lane) (Const base))
  (Publish Lane
    (Select (eqE (Var PivotReg) (Const 0)) (plusE (Var KeyReg) (Const 1))
      (Select (eqE (minusE (Var PivotReg) (Const 1)) (Var MidReg)) (Const 0)
        (Select (ltE (minusE (Var PivotReg) (Const 1)) (Var MidReg)) (plusE (Var KeyReg) (Const 1))
          (plusE (minusE (Var KeyReg) (Const 4)) (Const 1)))))))).

Definition pattern_stage base xs :=
  Stage (length xs) (banks
    (packed (length xs) (array (map (fun p => token_word (fst p)) xs)) (array (markers xs)))
    (array (map snd xs)))
  (pattern_program (length xs) base) (word_at (map (local_piece base) xs)).

Lemma pattern_legal base xs : legal_stage (pattern_stage base xs).
Proof.
  split; [intros i I; split; auto|intros; exact H1]; change (i<length xs) in I.
  cbn [pattern_stage write_at inputs local pattern_program execute eval plusE minusE eqE ltE
       unshifted calculate setreg banks output fst snd].
  rewrite packed_right; rewrite packed_left by assumption.
  unfold array, markers, word_at.
  rewrite !(read_map _ _ (rank_token 0,0)) by assumption.
  rewrite (nth_indep (map _ _) _ (local_piece base (rank_token 0,0))) by (rewrite length_map; assumption).
  rewrite map_nth.
  destruct (nth i xs (rank_token 0,0)) as [[r|g|k|o] d]; cbn [marker local_piece token_word slot_word fst snd Nat.eqb Nat.b2n];
    try (rewrite Nat.add_1_r; reflexivity).
  all: try lia.
  rewrite ?Nat.sub_succ, ?Nat.sub_0_r.
  destruct (Nat.compare_spec k (d-base)) as [E|L|G].
  - now rewrite (proj2 (Nat.eqb_eq _ _) E).
  - rewrite (proj2 (Nat.eqb_neq k (d-base)) ltac:(lia)), (proj2 (Nat.ltb_lt _ _) L); simpl; lia.
  - rewrite (proj2 (Nat.eqb_neq k (d-base)) ltac:(lia)), (proj2 (Nat.ltb_ge k (d-base)) ltac:(lia)).
    cbn [Nat.eqb Nat.b2n slot_word token_word]; destruct k; simpl; lia.
Qed.

Definition hole_pos ps i := if word_at ps i =? 0 then i else length ps.
Definition hole_marks ps := tabulate (length ps) (hole_pos ps).
Definition hole_stage ps :=
  Stage (length ps) (banks (word_at ps) empty)
    (Publish Lane (Select (eqE (ReadAt LeftBank Lane) (Const 0)) Lane (Const (length ps))))
    (data (length ps) (hole_marks ps)).

Lemma holes_legal ps : legal_stage (hole_stage ps).
Proof.
  split; [intros i I; split; auto|intros; exact H1]; change (i<length ps) in I.
  cbn [hole_stage write_at inputs local execute eval eqE calculate banks output fst snd]; unfold data.
  rewrite (nth_indep _ _ 0) by (unfold hole_marks; rewrite tabulate_length; assumption).
  unfold hole_marks; rewrite tabulate_read by assumption.
  unfold hole_pos; destruct (word_at ps i =? 0); reflexivity.
Qed.

Definition candidate_pos ps := minimum (length ps) (hole_marks ps) (scan_depth (length ps)) 0.

Lemma hole_position_character ps :
  match hole_position ps with
  | None => forall i, i<length ps -> exists t, nth i ps None = Some t
  | Some p => p<length ps /\ nth p ps None = None /\
      forall i, i<p -> exists t, nth i ps None = Some t
  end.
Proof.
  induction ps as [|[t|] ps IH]; cbn [hole_position length].
  - intros; lia.
  - destruct (hole_position ps) as [p|]; cbn [option_map].
    + destruct IH as [L [M F]]; split; [lia|]; split; [assumption|].
      intros [|i] I; [eexists; reflexivity|]; apply F; lia.
    + intros [|i] I; [eexists; reflexivity|]; apply IH; lia.
  - split; [lia|]; split; [reflexivity|intros; lia].
Qed.

Lemma hole_data ps j :
  data (length ps) (hole_marks ps) j =
  if j <? length ps then hole_pos ps j else length ps.
Proof.
  unfold data; destruct (Nat.ltb_spec j (length ps)).
  - rewrite (nth_indep _ _ 0) by (unfold hole_marks; rewrite tabulate_length; lia).
    now apply tabulate_read.
  - apply nth_overflow; unfold hole_marks; rewrite tabulate_length; lia.
Qed.

Theorem candidate_pos_exact ps :
  candidate_pos ps = match hole_position ps with Some i => i | None => length ps end.
Proof.
  unfold candidate_pos; set (n:= length ps).
  pose proof (covers n) as C.
  pose proof (Nat.pow_nonzero 2 (scan_depth n) ltac:(lia)) as P.
  pose proof (hole_position_character ps) as H; fold n in H.
  set (m := minimum n (hole_marks ps) (scan_depth n) 0).
  assert (M : forall q, q<m <-> forall j, j<2^scan_depth n ->
     q < (if j <? n then hole_pos ps j else n)).
  { intros q; unfold m; rewrite minimum_spec. split; intros A j J.
    - unfold n; rewrite <- hole_data; apply A; lia.
    - unfold n; rewrite hole_data; apply A; lia. }
  destruct (hole_position ps) as [p|] eqn:HP.
  - destruct H as [L [E All]].
    assert (O : hole_pos ps p = p) by (unfold hole_pos, word_at; now rewrite E).
    assert (R : m <= p).
    { destruct (Nat.lt_ge_cases p m); [|lia]; apply M with (j:=p) in H; try lia.
      rewrite (proj2 (Nat.ltb_lt _ _) L), O in H; lia. }
    destruct (Nat.lt_ge_cases m p) as [B|B]; [|lia].
    assert (X : m<m).
    { apply M; intros j J; destruct (Nat.ltb_spec j n) as [D|D]; [|lia].
      unfold hole_pos; destruct (Nat.lt_ge_cases j p) as [S|S].
      + destruct (All j S) as [t T]; unfold word_at; rewrite T; cbn [slot_word Nat.eqb]; fold n; lia.
      + destruct (word_at ps j =? 0); fold n; lia. }
    lia.
  - assert (D : forall j, (if j <? n then hole_pos ps j else n) = n).
    { intro j; destruct (Nat.ltb_spec j n) as [B|B]; auto.
      destruct (H j B) as [t T]; unfold hole_pos, word_at; now rewrite T. }
    destruct (Nat.lt_trichotomy m n) as [A|[E|A]]; auto.
    + assert (m<m) by (apply M; intros j J; rewrite D; assumption); lia.
    + pose proof (proj1 (M n) A 0 ltac:(lia)) as U; rewrite D in U; lia.
Qed.

Definition position_stages base xs :=
  let ps := map (local_piece base) xs in let n := length ps in
  pattern_stage base xs :: hole_stage ps :: min_stages n (hole_marks ps) (scan_depth n).

Theorem first_hole_pram root b :
  let xs := annotated root b in let n:=size b in let ps:=pattern 0 b in
  Forall legal_stage (position_stages root xs) /\
  work (position_stages root xs) <= 100*n*(scan_depth n+1) /\
  span (position_stages root xs) <= 100*(scan_depth n+1) /\
  candidate_pos ps = match first 0 b with Some p=>p | None=>n end.
Proof.
  intros xs n ps; unfold position_stages.
  assert (E : map (local_piece root) xs = ps).
  { unfold xs, ps; rewrite <- (Nat.add_0_r root) at 2; apply annotation_pattern. }
  rewrite E; assert (N : length ps=n) by apply pattern_size.
  assert (X : length xs=n) by apply annotated_size.
  rewrite N; destruct (min_construction n (hole_marks ps) (scan_depth n)) as [F [W T]].
  assert (K : length (hole_marks ps)=n) by (unfold hole_marks; now rewrite tabulate_length).
  rewrite K in W.
  split; [constructor; [apply pattern_legal|constructor; [apply holes_legal|exact F]]|].
  set (tail := min_stages n (hole_marks ps) (scan_depth n)).
  change (stage_work (pattern_stage root xs)+(stage_work (hole_stage ps)+work tail) <= 100*n*(scan_depth n+1) /\
          stage_span (pattern_stage root xs)+(stage_span (hole_stage ps)+span tail) <= 100*(scan_depth n+1) /\ candidate_pos ps = match first 0 b with Some p=>p | None=>n end).
  pose proof (stage_work_bound (pattern_stage root xs)) as A; pose proof (stage_span_bound (pattern_stage root xs)) as B.
  pose proof (stage_work_bound (hole_stage ps)) as C; pose proof (stage_span_bound (hole_stage ps)) as D.
  cbn [pattern_stage hole_stage pattern_program unshifted local lanes budget expression_bound plusE
       eqE ltE minusE Nat.max Nat.add] in A,B,C,D.
  rewrite X in A; rewrite N in C; fold tail in W,T.
  split; [nia|]; split; [lia|]; rewrite candidate_pos_exact, N; unfold ps; now rewrite body_first.
Qed.
