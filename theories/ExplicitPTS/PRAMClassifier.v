From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals PairSchedule BlockNames
  PRAMScan PRAMNames PRAMTables PRAMClosed PRAMCompare PRAMRows PRAMPattern.
Import ListNotations.

Fixpoint sizes t :=
  match t with node o a b => size t :: sizes a ++ sizes b | _ => [size t] end.

Lemma sizes_length t : length (sizes t)=size t.
Proof. induction t; cbn [sizes length size]; now rewrite ?length_app, ?IHt1, ?IHt2. Qed.

Lemma root_node t d : nth 0 (annotated d t) (rank_token 0,0) = (nth 0 (Intervals.prefix t) (rank_token 0),d).
Proof. destruct t; reflexivity. Qed.
Lemma erase_annotations t : forall d, map fst (annotated d t) = Intervals.prefix t.
Proof. induction t; intros d; simpl; now rewrite ?map_app, ?IHt1, ?IHt2. Qed.

Lemma subtree_arrays T : forall d p,
  match subtree T p with
  | None => size T<=p
  | Some v => exists pre post k,
      annotated d T = pre ++ annotated k v ++ post /\ length pre=p /\
      nth p (sizes T) 0=size v
  end.
Proof.
  induction T as [r|g|idx|o a IH b J]; intros d [|p]; cbn [subtree];
    try (exists [],[],d; rewrite app_nil_r; repeat split; reflexivity);
    try (simpl; lia).
  destruct (Nat.ltb_spec p (size a)) as [L|R].
  - specialize (IH d p); destruct (subtree a p) as [v|]; [|lia].
    destruct IH as (pre & post & k & A & P & S).
    exists ((binary_token o,d)::pre), (post++annotated (under o d) b), k; cbn [annotated sizes length nth].
    rewrite A; split; [now rewrite !app_assoc|].
    rewrite app_nth1 by (rewrite sizes_length; lia); auto.
  - specialize (J (under o d) (p-size a)); destruct (subtree b (p-size a)) as [v|];
      [|cbn [size]; lia].
    destruct J as (pre & post & k & A & P & S).
    exists ((binary_token o,d)::annotated d a++pre), post,k; cbn [annotated sizes length nth].
    rewrite A; split; [now rewrite !app_assoc|].
    rewrite length_app, annotated_size, app_nth2 by (rewrite sizes_length; lia).
    rewrite sizes_length; split; [lia|assumption].
Qed.

Definition section_text (rows : list (token*nat)) := map fst rows.

Inductive verdict := Reject | Independent | Candidate (address length : nat).
Definition lower base (answer : answer) :=
  match answer with never=>Reject | always=>Independent
  | required p t=>Candidate (base+p) (size t) end.

(** The target subtree end, ambient depth and level minima are read at
    the first hole. These banks are shared between the occurrences. *)
Definition classify_ranges w top rows (ends : list nat) base tlen ps :=
  let p:=candidate_pos ps in let text:=section_text rows in
  if p =? length ps then
    if row_check w text base tlen base tlen ps then Independent else Reject
  else if p <? tlen then
    let atp := base+p in let len:=nth atp ends 0 in let d:=nth atp (map snd rows) 0 in
    if d <? range_min top (map (binder_level top) rows) atp len then
      if row_check w text base tlen atp len ps then Candidate atp len else Reject
    else Reject
  else Reject.

Lemma offset_slice {A} (pre middle post : list A) :
  slice (pre++middle++post) (length pre) (length middle)=middle.
Proof.
  unfold slice; rewrite skipn_app, skipn_all, Nat.sub_diag; simpl.
  rewrite firstn_app, firstn_all, Nat.sub_diag; simpl; apply app_nil_r.
Qed.

Lemma local_subrange {A} (xs pre body post : list A) pos :
  xs=pre++body++post -> pos=length pre ->
  pos+length body<=length xs /\ slice xs pos (length body)=body.
Proof.
  intros -> ->; split; [rewrite !length_app; lia|apply offset_slice].
Qed.

Theorem ranges_classify w top pre post b d T front back :
  let rows := pre++annotated d T++post in let text := section_text rows in
  length front=length pre -> PRAMNames.fits w text ->
  Forall (fun x => snd x < top) rows -> closed 0 T ->
  classify_ranges w top rows (front++sizes T++back) (length pre) (size T) (pattern 0 b) =
  lower (length pre) (classify b T).
Proof.
  intros rows text L F D CT.
  assert (XT : text=map fst pre++Intervals.prefix T++map fst post).
  { unfold text, section_text, rows; now rewrite !map_app, erase_annotations. }
  assert (RT : length pre+size T<=length text /\ slice text (length pre) (size T)=Intervals.prefix T).
  { rewrite <- (prefix_length T); eapply local_subrange; [exact XT|now rewrite length_map]. }
  destruct RT as [TB TE].
  assert (Q : forall value v, closed 0 v -> value+size v<=length text ->
    slice text value (size v)=Intervals.prefix v ->
    (row_check w text (length pre) (size T) value (size v) (pattern 0 b)=true <->
     substitute 0 v b=T)).
  { intros; apply prepared_substitution; assumption. }
  unfold classify_ranges; fold text; rewrite candidate_pos_exact, body_first; unfold classify.
  destruct (first 0 b) as [p|] eqn:Hole.
  - assert (P : p<length (pattern 0 b)).
    { pose proof (hole_position_character (pattern 0 b)) as H; rewrite body_first, Hole in H; tauto. }
    rewrite (proj2 (Nat.eqb_neq p (length (pattern 0 b))) ltac:(lia)).
    pose proof (subtree_arrays T d p) as S; destruct (subtree T p) as [v|] eqn:Sub.
    + destruct S as (u & z & k & Z & U & Sz).
      pose proof (subtree_bound _ _ _ Sub) as PB; rewrite (proj2 (Nat.ltb_lt _ _) PB).
      assert (E : nth (length pre+p) (front++sizes T++back) 0=size v).
      { rewrite <- L at 1; rewrite interval_read by (rewrite sizes_length; lia); exact Sz. }
      rewrite E; set (beforeV:=pre++u); set (afterV:=z++post).
      assert (Pos : length pre+p=length beforeV) by (unfold beforeV; rewrite length_app; lia).
      assert (Arr : rows=beforeV++annotated k v++afterV) by (unfold rows,beforeV,afterV; rewrite Z; now rewrite !app_assoc).
      assert (Start : nth (length pre+p) (map snd rows) 0=k).
      { rewrite Pos,Arr,!map_app; rewrite <- (length_map snd beforeV) at 1.
        replace (length (map snd beforeV)) with (length (map snd beforeV)+0) at 1 by lia.
        rewrite interval_read by (rewrite length_map, annotated_size; destruct v; simpl; lia).
        destruct v; reflexivity. }
      assert (Top : k<top).
      { assert (In (nth 0 (annotated k v) (rank_token 0,0)) rows).
        { rewrite Arr; apply in_or_app; right; apply in_or_app; left; apply nth_In.
          rewrite annotated_size; destruct v; simpl; lia. }
        apply (proj1 (Forall_forall _ _) D) in H; rewrite root_node in H; exact H. }
      assert (VC : k < range_min top (map (binder_level top) rows) (length pre+p) (size v) <-> closed 0 v).
      { rewrite Pos,Arr,!map_app; rewrite <- (length_map (binder_level top) beforeV) at 1; apply closed_range; assumption. }
      rewrite Start.
      assert (VT : text=map fst beforeV++Intervals.prefix v++map fst afterV).
      { unfold text, section_text; now rewrite Arr,!map_app,erase_annotations. }
      assert (R : length pre+p+size v<=length text /\ slice text (length pre+p) (size v)=Intervals.prefix v).
      { rewrite <- prefix_length; eapply local_subrange; [exact VT|rewrite length_map; exact Pos]. }
      destruct (closed_dec 0 v) as [C|C].
      * rewrite (proj2 (Nat.ltb_lt _ _) (proj2 VC C)); destruct R as [VB VE].
        assert (W : row_check w text (length pre) (size T) (length pre+p) (size v) (pattern 0 b)=ClosedTarget.fits 0 v b T).
        { apply Bool.eq_true_iff_eq; rewrite (Q _ _ C VB VE), fits_spec by assumption; reflexivity. }
        rewrite W; now destruct (ClosedTarget.fits 0 v b T).
      * assert (N : range_min top (map (binder_level top) rows) (length pre+p) (size v) <= k).
        { apply Nat.nlt_ge; intro A; now apply C,VC. }
        rewrite (proj2 (Nat.ltb_ge _ _) N); reflexivity.
    + rewrite (proj2 (Nat.ltb_ge _ _) S); reflexivity.
  - rewrite Nat.eqb_refl.
    assert (W : row_check w text (length pre) (size T) (length pre) (size T) (pattern 0 b)=ClosedTarget.fits 0 (rank 0) b T).
    { apply Bool.eq_true_iff_eq; rewrite (Q _ _ CT TB TE), fits_spec by exact I.
      rewrite (absent_independent b 0 T (rank 0) Hole); reflexivity. }
    rewrite W; now destruct (ClosedTarget.fits 0 (rank 0) b T).
Qed.

Definition accepts_range w text x arg len :=
  match x with Reject => false | Independent => true
  | Candidate v vlen => (len =? vlen) && range_query w text arg v vlen end.

Lemma candidate_interval T p v : subtree T p=Some v ->
  exists pre post, Intervals.prefix T=pre++Intervals.prefix v++post /\ length pre=p.
Proof.
  intros H; pose proof (subtree_arrays T 0 p) as A; rewrite H in A.
  destruct A as (pre & post & d & E & L & _); exists (map fst pre),(map fst post).
  apply (f_equal (map fst)) in E; rewrite !map_app,!erase_annotations in E.
  rewrite length_map; auto.
Qed.

Theorem classified_argument w top pre post b d T front back a arg :
  let rows := pre++annotated d T++post in let text := section_text rows in
  length front=length pre -> PRAMNames.fits w text -> Forall (fun x=>snd x<top) rows ->
  closed 0 T -> arg+size a<=length text -> slice text arg (size a)=Intervals.prefix a ->
  (accepts_range w text
     (classify_ranges w top rows (front++sizes T++back) (length pre) (size T) (pattern 0 b))
     arg (size a) = true <-> substitute 0 a b=T).
Proof.
  intros rows text L F D CT AB AR; rewrite (ranges_classify _ _ _ _ _ _ _ _ _ L F D CT).
  destruct (one_test_per_pair b T CT) as [Exact Detail]; rewrite <- Exact.
  destruct (classify b T) as [| |p v] eqn:E; cbn [accepts_range accepts lower]; try tauto; try (split; intuition discriminate).
  destruct (Detail p v eq_refl) as [_ [S C]]; destruct (candidate_interval T p v S) as (u & z & Z & U).
  assert (X : text=(map fst pre++u)++Intervals.prefix v++(z++map fst post)).
  { unfold text,section_text,rows; rewrite !map_app,erase_annotations,Z; now rewrite !app_assoc. }
  assert (R : length pre+p+size v<=length text /\ slice text (length pre+p) (size v)=Intervals.prefix v).
  { rewrite <- prefix_length; eapply local_subrange; [exact X|rewrite length_app,length_map; lia]. }
  destruct R as [VB VE]; rewrite andb_true_iff, Nat.eqb_eq; split.
  - intros [N Q]; rewrite <- N in Q; apply range_query_correct in Q; try assumption; try lia;
      try (destruct a; simpl; lia).
    rewrite AR,N,VE in Q; now apply prefix_inj.
  - intros ->; split; [reflexivity|]; apply range_query_correct; auto.
    + destruct v; simpl; lia.
    + now rewrite AR,VE.
Qed.
