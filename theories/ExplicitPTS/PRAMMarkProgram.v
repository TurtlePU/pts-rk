From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals Streaming BlockNames
  PRAMScan PRAMNames PRAMProgram PRAMTables PRAMClosed PRAMViews PRAMClassifier
  PRAMInline PRAMInlineProgram PRAMMarks PRAMMarkIndex PRAMArrows PRAMClassifyProgram.
Import ListNotations.

Definition desc_word opt i :=
  match opt with None=>0 | Some a=>match i with 0=>1 | 1=>redex_length a
  | 2=>body_begin a | 3=>body_size a | 4=>arg_begin a | _=>arg_size a end end.
Definition fieldE i x rest := Select (eqE Lane (Const i)) x rest.
Definition describe p :=
  let p1:=Const (S p) in let p2:=Const (S (S p)) in
  let body:=plusE p2 (ReadAt RightBank p2) in
  let arg:=plusE p1 (ReadAt RightBank p1) in
  Assign LowReg body (Assign HighReg arg
    (Publish Lane (fieldE 0 (Const 1) (fieldE 1 (ReadAt RightBank (Const p))
      (fieldE 2 (Var LowReg) (fieldE 3 (ReadAt RightBank (Var LowReg))
        (fieldE 4 (Var HighReg) (ReadAt RightBank (Var HighReg))))))))).
Definition index_code n p :=
  Branch (ltE (Const (S p)) (Const n))
    (Branch (eqE (ReadAt LeftBank (Const p)) (Const 1))
      (Branch (eqE (ReadAt LeftBank (Const (S p))) (Const 2)) (describe p) (Publish Lane (Const 0)))
      (Publish Lane (Const 0))) (Publish Lane (Const 0)).
Definition descriptor_stage tags lens p := Stage 6 (banks (array tags) (array lens))
  (index_code (length tags) p)
  (desc_word (if S p<?length tags then indexed_mark tags lens p else None)).

Lemma descriptor_correct tags lens p : legal_stage (descriptor_stage tags lens p).
Proof.
  assert (W : forall i, i<6 -> write_at (descriptor_stage tags lens p) i =
    (i,output (descriptor_stage tags lens p) i)).
  { intros i I; unfold write_at; cbn [descriptor_stage inputs local output index_code execute eval
        ltE eqE plusE calculate banks fst snd]; unfold indexed_mark,array,read_length.
    destruct (S p <? length tags); [|reflexivity].
    destruct (nth p tags 0=?1); [|reflexivity]; destruct (nth (S p) tags 0=?2); [|reflexivity].
    cbn [describe execute eval plusE calculate setreg banks];
      destruct i as [|[|[|[|[|[|i]]]]]]; try lia; reflexivity. }
  split; intros; rewrite ?W in * by assumption; cbn [fst snd] in *; auto.
Qed.

Lemma bounded_index s p : (if S p<?size s then indexed_mark (kinds s) (lengths s) p else None)=
  indexed_mark (kinds s) (lengths s) p.
Proof.
  destruct (Nat.ltb_spec (S p) (size s)); auto; rewrite indexed_mark_exact.
  destruct (subtree s p) as [[r|g|idx|o a v]|] eqn:Q; auto; destruct o; auto.
  destruct a as [r|g|idx|o a b]; auto; destruct o; auto.
  pose proof (nodes_at s p) as HH; rewrite Q in HH; destruct HH as (pre&post&E&L);
    apply (f_equal (@length _)) in E; rewrite !length_app,!nodes_length in E; simpl in E; lia.
Qed.

Definition join_flags (a b c:bool) := Stage 1 (banks (fun j=>if j=?0 then Nat.b2n a else Nat.b2n b) (fun _=>Nat.b2n c))
  (Publish Lane (Select (ReadAt LeftBank (Const 0))
    (Select (ReadAt LeftBank (Const 1)) (ReadAt RightBank (Const 0)) (Const 0)) (Const 0)))
  (fun _=>Nat.b2n (a&&b&&c)).
Lemma join_flags_legal a b c : legal_stage (join_flags a b c).
Proof. destruct a,b,c; split; intros; split || idtac; auto. Qed.

Definition arrow_stages w text src dst n m rows tags lens pos :=
  descriptor_stage tags lens pos ::
  match indexed_mark tags lens pos with
  | None=>[scalar 0]
  | Some a=>
    let trail:=n-(pos+redex_length a) in
    let mid:=m-(pos+trail) in
    if pos+trail<=?m then
      let arg:=local_interval rows (arg_begin a) (arg_size a) in
      let body:=local_interval rows (body_begin a) (body_size a) in
      let target:=slice text (dst+pos) mid in
      [query_stage w text src dst pos] ++ full_inline arg body target ++
      [query_stage w text (src+(pos+redex_length a)) (dst+(pos+mid)) trail;
       join_flags (same_range w text src dst pos) (generated_eq arg body target)
                  (same_range w text (src+(pos+redex_length a)) (dst+(pos+mid)) trail)]
    else [scalar 0]
  end.

Lemma descriptor_cost tags lens pos :
  stage_work (descriptor_stage tags lens pos)<=500 /\ stage_span (descriptor_stage tags lens pos)<=100.
Proof.
  pose proof (static_bound (descriptor_stage tags lens pos) 6 80 ltac:(simpl;lia)
   ltac:(cbn [descriptor_stage index_code describe fieldE budget expression_bound plusE eqE ltE Nat.max Nat.add local];lia));lia.
Qed.
Lemma join_flags_cost a b c : stage_work (join_flags a b c)<=20 /\ stage_span (join_flags a b c)<=20.
Proof. exact (static_bound (join_flags a b c) 1 20 ltac:(reflexivity) ltac:(simpl;lia)). Qed.

Theorem arrow_pram w text src dst d s t pos :
  PRAMNames.fits w text -> src+size s<=length text -> dst+size t<=length text ->
  slice text src (size s)=Intervals.prefix s -> slice text dst (size t)=Intervals.prefix t ->
  let tr:=arrow_stages w text src dst (size s) (size t) (annotated d s) (kinds s) (lengths s) pos in
  Forall legal_stage tr /\ work tr<=1000*(size t+1)*(scan_depth (size t)+1) /\
  span tr<=1000*(scan_depth (size t)+1) /\
  exists final, In final tr /\ output final 0=Nat.b2n (check_mark s pos t).
Proof.
  intros F SB TB S T tr; rewrite <- (indexed_arrow w text src dst d s t pos F SB TB S T).
  unfold tr,arrow_stages,mark_check; set (desc:=descriptor_stage _ _ _).
  assert (G:legal_stage desc) by apply descriptor_correct.
  destruct (descriptor_cost (kinds s) (lengths s) pos) as [W Z]; fold desc in W,Z.
  assert (SW : stage_work (scalar 0)<=3 /\ stage_span (scalar 0)<=3) by
    (exact (static_bound (scalar 0) 1 3 ltac:(reflexivity) ltac:(reflexivity))).
  rewrite indexed_mark_exact; destruct (subtree s pos) as [[r|g|idx|o a v]|] eqn:Q;
    try destruct o; try destruct a as [r|g|idx|o a b]; try destruct o.
  all: try solve [split; [constructor; auto; constructor; auto using scalar_legal|];
    rewrite !work_cons,!span_cons; change (work []) with 0; change (span []) with 0;
    split; [nia|]; split; [lia|]; exists (scalar 0); split; [simpl;auto|reflexivity]].
  cbn [redex_length arg_begin arg_size body_begin body_size].
  set (old:=size (redex a b v)); set (trail:=size s-(pos+old)); set (mid:=size t-(pos+trail)).
  assert (Old:pos+old<=size s).
  { pose proof (nodes_at s pos) as H; rewrite Q in H; destruct H as (pre&post&E&L);
    apply (f_equal (@length _)) in E; rewrite !length_app,!nodes_length in E;
    change (size s=length pre+(old+length post)) in E;lia. }
  destruct (Nat.leb_spec (pos+trail) (size t)) as [B|B].
  2:{ split; [constructor; auto; constructor; auto using scalar_legal|];
    rewrite !work_cons,!span_cons; change (work []) with 0; change (span []) with 0;
    split; [nia|]; split; [lia|]; exists (scalar 0); split; [simpl; auto|reflexivity]. }
  set (p:=query_stage w text src dst pos); set (z:=query_stage w text (src+(pos+old)) (dst+(pos+mid)) trail).
  pose proof (indexed_query_cost w text src dst pos F ltac:(lia) ltac:(lia)) as (PL&PW&PT&PE).
  pose proof (indexed_query_cost w text (src+(pos+old)) (dst+(pos+mid)) trail F ltac:(unfold trail;lia)
    ltac:(unfold mid;lia)) as (ZL&ZW&ZT&ZE); fold p in PL,PW,PT; fold z in ZL,ZW,ZT.
  set (ys:=slice text (dst+pos) mid); set (arg:=local_interval _ _ (size v)); set (body:=local_interval _ _ (size b)).
  destruct (inline_machine arg body ys) as (L&A&C&flag&I&D); set (runs:=full_inline arg body ys).
  fold runs in L,A,C,I; assert (N:length ys=mid) by (apply exact_length; unfold mid; lia).
  rewrite N in A,C; pose proof (scan_depth_mono mid (size t) ltac:(unfold mid;lia)).
  set (j:=join_flags _ _ _); assert (J:legal_stage j) by apply join_flags_legal.
  pose proof (join_flags_cost (same_range w text src dst pos) (generated_eq arg body ys)
    (same_range w text (src+(pos+old)) (dst+(pos+mid)) trail)) as X; fold j in X.
  split; [constructor; auto; repeat rewrite Forall_app; intuition (auto using Forall_nil, Forall_cons)|].
  rewrite work_cons,span_cons,!work_app,!span_app,!work_cons,!span_cons.
  change (work []) with 0; change (span []) with 0; split; [unfold mid in *; nia|]; split; [lia|].
  exists j; split; [right; apply in_or_app; right; apply in_or_app; right; simpl; auto|reflexivity].
Qed.
