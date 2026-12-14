From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals PRAMProgram PRAMTables.
Import ListNotations.

(** Zero encodes a variable whose binder precedes the whole array.
    Otherwise d-k is the one-based level. At a non-variable we store
    the strictly greatest level. *)
Fixpoint annotated (d : nat) (t : tree) : list (token*nat) :=
  match t with
  | rank r => [(rank_token r,d)] | index k => [(index_token k,d)]
  | symbol g => [(global_token g,d)]
  | node o a b => (binary_token o,d)::annotated d a++annotated (under o d) b
  end.

Definition binder_level top (x : token*nat) :=
  match fst x with index_token k => snd x - k | _ => top end.

Lemma annotated_size t : forall d, length (annotated d t) = size t.
Proof. induction t; cbn [annotated length size]; intros; rewrite ?length_app, ?IHt1, ?IHt2; auto. Qed.

Theorem levels_closed t top base k : base < top ->
  (Forall (fun n => base<n) (map (binder_level top) (annotated (base+k) t)) <-> closed k t).
Proof.
  intro P; revert k; induction t as [r|g|idx|o a IH b J]; intros k;
    cbn [annotated closed map binder_level fst snd].
  - rewrite Forall_cons_iff; intuition auto.
  - rewrite Forall_cons_iff; intuition auto.
  - rewrite Forall_cons_iff; split; [intros [? _]; lia|intro; split; [lia|constructor]].
  - rewrite Forall_cons_iff, map_app, Forall_app, IH.
    replace (under o (base+k)) with (base+under o k) by (destruct o; simpl; lia).
    rewrite J; tauto.
Qed.

Definition data (top : nat) (xs : list nat) i := nth i xs top.

Fixpoint minimum (top : nat) (xs : list nat) h : nat -> nat :=
  match h with
  | 0 => data top xs
  | S k => let prev := minimum top xs k in
    fun i => Nat.min (prev i) (prev (i+2^k))
  end.

Lemma minimum_spec top xs h : forall i base,
  base < minimum top xs h i <->
    forall j, i<=j<i+2^h -> base < data top xs j.
Proof.
  induction h; intros i base.
  - simpl; split; [intros L j J; replace j with i by lia; exact L|intro H; apply H; lia].
  - cbn [minimum]; rewrite Nat.min_glb_lt_iff, !IHh, Nat.pow_succ_r'.
    split.
    + intros [L R] j J; destruct (Nat.lt_ge_cases j (i+2^h)); [apply L|apply R]; lia.
    + intro H; split; intros j J; apply H; lia.
Qed.

Lemma minimum_outside top xs h : forall i, length xs <= i -> minimum top xs h i = top.
Proof.
  induction h; intros i O.
  - cbn [minimum data]; unfold data; now apply nth_overflow.
  - cbn [minimum]; rewrite !IHh by lia; apply Nat.min_id.
Qed.

Definition range_min top xs i len :=
  let h := Nat.log2 len in
  Nat.min (minimum top xs h i) (minimum top xs h (i+(len-2^h))).

Theorem range_min_spec top xs i len base : 0<len ->
  (base < range_min top xs i len <->
   forall j, i<=j<i+len -> base < data top xs j).
Proof.
  intro L; unfold range_min; rewrite Nat.min_glb_lt_iff, !minimum_spec.
  pose proof (Nat.log2_spec len L) as D; rewrite Nat.pow_succ_r' in D.
  split.
  - intros [A B] j J; destruct (Nat.lt_ge_cases j (i+2^Nat.log2 len)); [apply A|apply B]; lia.
  - intros Q; split; intros j J; apply Q; lia.
Qed.

Lemma interval_read {A} (xs ys zs : list A) (d : A) j : j<length ys ->
  nth (length xs+j) (xs++ys++zs) d = nth j ys d.
Proof.
  intros J; rewrite app_nth2 by lia; replace (length xs+j-length xs) with j by lia;
  now rewrite app_nth1 by assumption.
Qed.

Theorem closed_range pre post top d t : d<top ->
  (d < range_min top (pre ++ map (binder_level top) (annotated d t) ++ post)
    (length pre) (size t) <-> closed 0 t).
Proof.
  intro P; assert (N : 0<size t) by (destruct t; simpl; lia).
  rewrite range_min_spec by exact N; rewrite <- (levels_closed t top d 0 P), Nat.add_0_r.
  set (xs := map (binder_level top) (annotated d t)).
  assert (W : length xs = size t) by (unfold xs; rewrite length_map, annotated_size; auto).
  split.
  - intro H; apply Forall_forall; intros x I; apply In_nth_error in I as [j E].
    assert (J : j<length xs) by (apply nth_error_Some; congruence).
    specialize (H (length pre+j) ltac:(lia)); unfold data in H.
    rewrite interval_read in H by assumption; erewrite nth_error_nth in H by exact E; exact H.
  - intros F j J; replace j with (length pre+(j-length pre)) by lia.
    unfold data; rewrite interval_read by lia.
    apply (proj1 (Forall_forall _ _) F); apply nth_In; lia.
Qed.

Definition marker (t : token) := match t with index_token k => S k | _ => 0 end.
Definition marker_code := Publish Lane
  (Select (eqE (ReadAt LeftBank Lane) (Const 2))
          (plusE (ReadAt RightBank Lane) (Const 1)) (Const 0)).
Definition level_code top := Publish Lane
  (Select (eqE (ReadAt LeftBank Lane) (Const 0)) (Const top)
          (minusE (ReadAt RightBank Lane) (minusE (ReadAt LeftBank Lane) (Const 1)))).
Definition markers (xs : list (token*nat)) := map (fun p => marker (fst p)) xs.
Definition marks_stage (xs : list (token*nat)) := Stage (length xs)
  (banks (array (map (fun p => tag_word (fst p)) xs)) (array (map (fun p => payload_word (fst p)) xs)))
  marker_code (array (markers xs)).
Definition levels_stage top (xs : list (token*nat)) := Stage (length xs)
  (banks (array (markers xs)) (array (map snd xs)))
  (level_code top) (data top (map (binder_level top) xs)).

Lemma markers_legal xs : legal_stage (marks_stage xs).
Proof.
  split; [intros i I; split; auto|intros; exact H1].
  cbn [marks_stage write_at inputs local execute eval eqE plusE calculate fst snd output marker_code banks].
  unfold array, markers; rewrite !(PRAMNames.read_map _ _ (rank_token 0,0)) by assumption.
  destruct (nth i xs (rank_token 0,0)) as [[r|g|k|o] d]; simpl; lia.
Qed.

Lemma levels_legal top xs : legal_stage (levels_stage top xs).
Proof.
  split; [intros i I; split; auto|intros; exact H1].
  change (i<length xs) in I.
  cbn [levels_stage write_at inputs local execute eval eqE minusE calculate fst snd output level_code banks].
  unfold array, markers, data.
  rewrite (nth_indep _ _ 0) by (rewrite length_map; assumption).
  rewrite !(PRAMNames.read_map _ _ (rank_token 0,0)) by assumption.
  destruct (nth i xs (rank_token 0,0)) as [[r|g|k|o] d]; cbn [binder_level marker fst snd Nat.eqb Nat.b2n]; rewrite ?Nat.sub_succ, ?Nat.sub_0_r; auto.
Qed.

Definition minE x y := Select (ltE x y) x y.
Definition min_code n top dist :=
  Assign MidReg (plusE Lane (Const dist))
    (Publish Lane (minE (ReadAt LeftBank Lane)
      (Select (ltE (Var MidReg) (Const n)) (ReadAt LeftBank (Var MidReg)) (Const top)))).
Definition minimum_stage top xs h := Stage (length xs) (banks (minimum top xs h) empty)
  (min_code (length xs) top (2^h)) (minimum top xs (S h)).

Lemma minimum_legal top xs h : legal_stage (minimum_stage top xs h).
Proof.
  split; [intros i I; split; auto|intros; exact H1].
  cbn [minimum_stage write_at inputs local min_code minE execute eval ltE plusE calculate
    fst snd output setreg banks].
  cbn [minimum]; set (v := minimum top xs h).
  destruct (Nat.ltb_spec (i+2^h) (length xs)) as [B|B]; cbn [Nat.b2n Nat.eqb].
  - destruct (Nat.ltb_spec (v i) (v (i+2^h))); cbn [Nat.b2n Nat.eqb];
    [apply Nat.min_l|apply Nat.min_r]; lia.
  - change (v (i+2^h) = top) in * || idtac.
    assert (E : v (i+2^h)=top) by (apply minimum_outside; lia).
    rewrite E; destruct (Nat.ltb_spec (v i) top); cbn [Nat.b2n Nat.eqb];
    [apply Nat.min_l|apply Nat.min_r]; lia.
Qed.

Fixpoint min_stages (top : nat) xs h :=
  match h with 0 => []
  | S k => min_stages top xs k ++ [minimum_stage top xs k] end.
Definition scope_stages top xs h := marks_stage xs :: levels_stage top xs ::
  min_stages top (map (binder_level top) xs) h.

Theorem min_construction top xs h :
  Forall legal_stage (min_stages top xs h) /\
  work (min_stages top xs h) <= 40*length xs*h /\ span (min_stages top xs h) <= 40*h.
Proof.
  induction h; cbn [min_stages].
  - split; [constructor|]; unfold work, span; simpl; lia.
  - destruct IHh as [L [W T]]; split.
    + apply Forall_app; split; auto; constructor; [apply minimum_legal|constructor].
    + rewrite work_app, span_app.
      change (work (min_stages top xs h)+(stage_work (minimum_stage top xs h)+0) <= 40*length xs*S h /\
              span (min_stages top xs h)+(stage_span (minimum_stage top xs h)+0) <= 40*S h).
      pose proof (stage_work_bound (minimum_stage top xs h)) as P.
      pose proof (stage_span_bound (minimum_stage top xs h)) as Q.
      cbn [minimum_stage min_code minE budget expression_bound plusE ltE Nat.add Nat.max local lanes] in P,Q; nia.
Qed.

Theorem scope_table_pram top xs :
  let n := length xs in let h := Nat.log2 n in
  Forall legal_stage (scope_stages top xs h) /\
  work (scope_stages top xs h) <= 40*n*(h+1) /\ span (scope_stages top xs h) <= 40*(h+1).
Proof.
  intros n h; destruct (min_construction top (map (binder_level top) xs) h) as [L [W T]].
  rewrite length_map in W; fold n in W; split.
  - constructor; [apply markers_legal|constructor; [apply levels_legal|assumption]].
  - set (ss := min_stages top (map (binder_level top) xs) h); fold ss in W,T.
    change (stage_work (marks_stage xs)+(stage_work (levels_stage top xs)+work ss) <= 40*n*(h+1) /\
            stage_span (marks_stage xs)+(stage_span (levels_stage top xs)+span ss) <= 40*(h+1)).
    pose proof (stage_work_bound (marks_stage xs)) as A; pose proof (stage_span_bound (marks_stage xs)) as B.
    pose proof (stage_work_bound (levels_stage top xs)) as C; pose proof (stage_span_bound (levels_stage top xs)) as D.
    cbn [marks_stage levels_stage marker_code level_code budget expression_bound plusE minusE eqE
         Nat.add Nat.max local lanes] in A,B,C,D; fold n in A,C; nia.
Qed.
