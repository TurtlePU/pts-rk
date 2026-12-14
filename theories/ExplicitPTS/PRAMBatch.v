From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals FileCosts CompactMachine
  PRAMScan PRAMProgram PRAMTables PRAMClosed PRAMPattern PRAMClassifier PRAMClassifyProgram PRAMJobs.
Import ListNotations.

(** There is one catalog cell per declaration, including a vacant cell
    for a non-product. A product cell holds its two field pointers and
    their lengths. The argument belongs to the individual use site. *)
Record product_fields := Fields { domain : tree; codomain : tree;
                                  domain_start : nat; body_start : nat }.
Definition catalog := list (option product_fields).
Definition sites := list (nat*nat).
Definition dom_size opt := match opt with None=>0 | Some f=>size (domain f) end.
Definition body_size opt := match opt with None=>0 | Some f=>size (codomain f) end.
Definition select_big h (fs:catalog) := filter (fun f=>h<?dom_size f) fs.
Definition big_flag h (fs:catalog) i := if h<?dom_size (nth i fs None) then 1 else 0.
Definition big_number h fs i := before (scan (big_flag h fs) (scan_depth (length fs))) i.

Lemma big_number_filter h fs i : i<=length fs ->
  big_number h fs i=length (select_big h (firstn i fs)).
Proof.
  intro I; unfold big_number; rewrite scan_exclusive by assumption.
  revert i I; induction fs as [|f fs IH]; intros [|i] I; try reflexivity; [simpl in I;lia|].
  cbn [firstn]; rewrite PRAMRadix.prefix_shift.
  change ((if h <? dom_size f then 1 else 0)+PRAMScan.prefix (big_flag h fs) i=length (select_big h (f::firstn i fs))).
  rewrite IH by (simpl in I;lia); unfold select_big; cbn [filter]; destruct (h<?dom_size f); reflexivity.
Qed.

Lemma index_big h fs j f : nth_error fs j=Some f -> h<dom_size f ->
  nth_error (select_big h fs) (big_number h fs j)=Some f.
Proof.
  intros E P; assert (I:j<length fs) by (apply nth_error_Some; congruence).
  rewrite big_number_filter by lia; apply nth_error_split in E as (a & b & -> & <-).
  rewrite firstn_app, firstn_all, Nat.sub_diag; cbn [firstn]; rewrite app_nil_r.
  unfold select_big; rewrite filter_app,nth_error_app2 by lia; rewrite Nat.sub_diag.
  cbn [filter]; now rewrite (proj2 (Nat.ltb_lt _ _) P).
Qed.

Definition layout (rows : list (token*nat)) (ends:list nat) (fs:catalog) :=
  forall f, In (Some f) fs ->
  (exists pre post front back d, length pre=domain_start f /\ length front=length pre /\
    rows=pre++annotated d (domain f)++post /\ ends=front++sizes (domain f)++back) /\
  closed 0 (domain f).

Definition pair_trace w top rows ends (src tgt : option product_fields) :=
  match src,tgt with
  | Some f,Some g=>classify_stages w top rows ends (domain_start g) (size (domain g)) 1 (annotated 1 (codomain f))
  | _,_=>[classify_pack Reject] end.
Definition pair_value (src tgt : option product_fields) := match src,tgt with
  | Some f, Some g=>lower (domain_start g) (classify (codomain f) (domain g)) | _,_=>Reject end.

Lemma pair_cell w top rows ends fs src tgt :
  layout rows ends fs -> PRAMNames.fits w (section_text rows) ->
  Forall (fun x=>snd x<top) rows ->
  (forall f, tgt=Some f -> In (Some f) fs) ->
  let b:=body_size src in let tr:=pair_trace w top rows ends src tgt in
  Forall legal_stage tr /\ work tr<=1150*(b+1)*(scan_depth b+1) /\
  span tr<=1150*(scan_depth b+1) /\ delivers tr (pair_value src tgt).
Proof.
  intros A F D I; destruct src as [f|],tgt as [g|]; cbn [body_size pair_trace pair_value].
  all: try solve [pose proof (static_bound (classify_pack Reject) 3 30 ltac:(simpl;lia) ltac:(simpl;lia)) as K;
    split; [constructor; [apply write_legal|constructor]|];
    split; [rewrite work_cons; change (work []) with 0; nia|];
    split; [rewrite span_cons; change (span []) with 0; lia|exact delivers_reject]].
  destruct (A g (I g eq_refl)) as [(pre&post&front&back&d&E&L&R&S) CT].
  rewrite <- E; subst rows ends; exact (pair_program w top pre post front back d (domain g) 1 (codomain f) L F D CT).
Qed.

Definition small_trace w top rows ends fs h r :=
  let f:=nth (fst r) fs None in
  if body_size f<=?h then pair_trace w top rows ends f (nth (snd r) fs None) else [].
Definition big_traces w top rows ends fs h :=
  flat_map (fun g=>map (fun f=>pair_trace w top rows ends f g) fs) (select_big h fs).
Definition batch_traces w top rows ends fs h (rs:sites) :=
  map (small_trace w top rows ends fs h) rs ++ big_traces w top rows ends fs h.

Lemma fleet_work_cons s ss : fleet_work (s::ss)=work s+fleet_work ss. Proof. reflexivity. Qed.
Lemma fleet_span_cons s ss : fleet_span (s::ss)=Nat.max (span s) (fleet_span ss). Proof. reflexivity. Qed.
Lemma fleet_work_app xs ys : fleet_work (xs++ys)=fleet_work xs+fleet_work ys.
Proof. induction xs; simpl; lia. Qed.
Lemma fleet_span_app xs ys : fleet_span (xs++ys)=Nat.max (fleet_span xs) (fleet_span ys).
Proof. induction xs; simpl; lia. Qed.

Definition body_mass fs := fold_right (fun opt n=>1+body_size opt+n) 0 fs.
Definition domain_mass fs := fold_right (fun opt n=>dom_size opt+n) 0 fs.
Lemma body_mass_member fs f : In f fs -> 1+body_size f<=body_mass fs.
Proof. induction fs; simpl; [tauto|intros [<-|I]; [|specialize (IHfs I)];lia]. Qed.
Lemma dom_big_count h fs : length (select_big h fs)*h<=domain_mass fs.
Proof.
  induction fs; simpl; [lia|]; unfold select_big in *; cbn [filter]; destruct (Nat.ltb_spec h (dom_size a)); simpl; lia.
Qed.
Lemma member_read (fs : catalog) j f : nth j fs None=Some f -> In (Some f) fs.
Proof.
  intros E; destruct (Nat.lt_ge_cases j (length fs)); [rewrite <- E; now apply nth_In|rewrite nth_overflow in E by lia; discriminate].
Qed.

Lemma small_batch w top rows ends fs h rs n :
  layout rows ends fs -> PRAMNames.fits w (section_text rows) -> Forall (fun x=>snd x<top) rows ->
  h<=n ->
  let traces:=map (small_trace w top rows ends fs h) rs in let rate:=1150*(scan_depth n+1) in
  Forall (Forall legal_stage) traces /\ fleet_work traces<=length rs*(h+1)*rate /\ fleet_span traces<=rate.
Proof.
  intros A F D H ss rate; unfold ss; induction rs as [|r rs [L [W T]]]; cbn [map].
  - split; [constructor|]; unfold fleet_work,fleet_span; simpl; lia.
  - change (small_trace w top rows ends fs h r) with (if body_size (nth (fst r) fs None)<=?h then
        pair_trace w top rows ends (nth (fst r) fs None) (nth (snd r) fs None) else []); destruct (Nat.leb_spec (body_size (nth (fst r) fs None)) h) as [P|P].
    + destruct (pair_cell w top rows ends fs (nth (fst r) fs None) (nth (snd r) fs None) A F D (member_read fs (snd r)))
        as [O [C [S _]]].
      pose proof (scan_depth_mono (body_size (nth (fst r) fs None)) n ltac:(lia)) as Z.
      assert (E:1150*(body_size (nth (fst r) fs None)+1)<=1150*(h+1)) by lia.
      assert (J:scan_depth (body_size (nth (fst r) fs None))+1<=scan_depth n+1) by lia.
      pose proof (Nat.mul_le_mono _ _ _ _ E J) as K.
      split; [now constructor|]; rewrite fleet_work_cons,fleet_span_cons; cbn [length]; unfold rate in *; split; [nia|lia].
    + split; [constructor; [constructor|assumption]|]; rewrite fleet_work_cons,fleet_span_cons; change (work []) with 0; change (span []) with 0; cbn [length]; nia.
Qed.

Lemma big_batch w top rows ends fs h n :
  layout rows ends fs -> PRAMNames.fits w (section_text rows) -> Forall (fun x=>snd x<top) rows ->
  body_mass fs<=n ->
  let traces:=big_traces w top rows ends fs h in let rate:=1150*(scan_depth n+1) in
  Forall (Forall legal_stage) traces /\ fleet_work traces<=length (select_big h fs)*body_mass fs*rate /\ fleet_span traces<=rate.
Proof.
  intros A F D H ss rate; unfold ss,big_traces; remember (select_big h fs) as targets eqn:E.
  assert (ALL:forall x, In x targets -> In x fs) by (rewrite E; unfold select_big; intros; eapply filter_In; eassumption).
  clear E; induction targets as [|g gs IH]; [split; [constructor|]; simpl; lia|].
  cbn [flat_map length]; specialize (IH ltac:(intros; apply ALL; right; assumption)) as [L [W T]].
  pose proof (fleet_bounds (fun f=>pair_trace w top rows ends f g) fs (fun f=>1+body_size f) rate rate) as J.
  assert (G : forall f, In f fs -> Forall legal_stage (pair_trace w top rows ends f g) /\
    work (pair_trace w top rows ends f g)<=(1+body_size f)*rate /\ span (pair_trace w top rows ends f g)<=rate).
  { intros f I; destruct (pair_cell w top rows ends fs f g A F D ltac:(intros g' <-;apply ALL; left;auto)) as [O [C [S _]]].
    pose proof (body_mass_member fs f I) as B; pose proof (scan_depth_mono (body_size f) n ltac:(lia)) as Z.
    split; auto; unfold rate; split; [nia|lia]. }
  destruct (J G) as [O [C S]]; fold (body_mass fs) in C.
  split; [now apply Forall_app|]; rewrite fleet_work_app,fleet_span_app; split; [nia|lia].
Qed.

Theorem compact_pair_batch w top rows ends fs rs n :
  layout rows ends fs -> PRAMNames.fits w (section_text rows) -> Forall (fun x=>snd x<top) rows ->
  body_mass fs<=n -> domain_mass fs<=n -> length rs<=n ->
  let h:=S (Nat.sqrt n) in let traces:=batch_traces w top rows ends fs h rs in
  Forall (Forall legal_stage) traces /\
  fleet_work traces<=3*((n+1)*(h+1)*(1150*(scan_depth (n+1)+1))) /\
  fleet_span traces<=1150*(scan_depth (n+1)+1).
Proof.
  intros A F D B G R h traces; unfold traces,batch_traces.
  pose proof (Nat.sqrt_spec n).
  assert (K : h<=n+1) by (unfold h; nia).
  destruct (small_batch w top rows ends fs h rs (n+1) A F D K) as (L&W&T).
  destruct (big_batch w top rows ends fs h (n+1) A F D ltac:(lia)) as (O&C&S).
  pose proof (dom_big_count h fs) as P; assert (N:length (select_big h fs)<=h) by (unfold h in *;nia).
  split; [now apply Forall_app|]; rewrite fleet_work_app,fleet_span_app; split; [|lia].
  set (rate:=1150*(scan_depth (n+1)+1)) in W,C.
  fold rate.
  assert (M : length (select_big h fs)*body_mass fs <= (n+1)*(h+1)).
  { rewrite (Nat.mul_comm (n+1)); apply Nat.mul_le_mono; lia. }
  assert (J : length rs*(h+1)<=(n+1)*(h+1)) by (apply Nat.mul_le_mono_r; lia).
  pose proof (Nat.mul_le_mono_r _ _ rate M); pose proof (Nat.mul_le_mono_r _ _ rate J).
  lia.
Qed.

Lemma nth_flat_rows {A B} (f:A->list B) xs n : (forall x, In x xs -> length (f x)=n) ->
  forall j x i, nth_error xs j=Some x -> i<n ->
  nth_error (flat_map f xs) (j*n+i)=nth_error (f x) i.
Proof.
  induction xs as [|y ys IH]; intros C [|j] x i E I; try discriminate.
  - injection E as <-; cbn [flat_map Nat.mul Nat.add]; apply nth_error_app1; rewrite C by (left;auto); auto.
  - cbn [flat_map Nat.mul]; rewrite nth_error_app2 by (rewrite C by (left;auto); lia).
    rewrite C by (left;auto); replace (n+j*n+i-n) with (j*n+i) by lia.
    apply IH; auto; intros; apply C; right; assumption.
Qed.

Lemma site_trace w top rows ends fs h rs k i j :
  nth_error rs k=Some (i,j) -> body_size (nth i fs None)<=h ->
  nth_error (batch_traces w top rows ends fs h rs) k=
    Some (pair_trace w top rows ends (nth i fs None) (nth j fs None)).
Proof.
  intros E B; unfold batch_traces; rewrite nth_error_app1 by
    (rewrite length_map;apply nth_error_Some;congruence).
  rewrite nth_error_map,E; cbn [option_map]; unfold small_trace; cbn [fst snd]; now rewrite (proj2 (Nat.leb_le _ _) B).
Qed.

Lemma cached_trace w top rows ends fs h rs i j src tgt :
  nth_error fs i=Some src -> nth_error fs j=Some tgt -> h<dom_size tgt ->
  nth_error (batch_traces w top rows ends fs h rs)
    (length rs+big_number h fs j*length fs+i)=Some (pair_trace w top rows ends src tgt).
Proof.
  intros S T G; unfold batch_traces; rewrite nth_error_app2 by (rewrite length_map;lia).
  rewrite length_map; replace (length rs+big_number h fs j*length fs+i-length rs)
    with (big_number h fs j*length fs+i) by lia.
  unfold big_traces; rewrite (nth_flat_rows _ _ (length fs) ltac:(intros;apply length_map)
    (big_number h fs j) tgt i (index_big _ _ _ _ T G) ltac:(apply nth_error_Some;congruence)).
  now rewrite nth_error_map,S.
Qed.

Lemma excess_body src tgt : closed 0 (domain tgt) -> size (domain tgt)<size (codomain src) ->
  pair_value (Some src) (Some tgt)=Reject.
Proof.
  intros D B; unfold pair_value; destruct (one_test_per_pair (codomain src) (domain tgt) D) as [U _].
  assert (N:forall v, substitute 0 v (codomain src)<>domain tgt).
  { intros v E; pose proof (PRAMInline.expanded_at_least (Streaming.annotate 0 v) (Streaming.annotate 0 (codomain src))
      ltac:(destruct v; simpl;lia)) as K; rewrite Streaming.substitution_stream,E,prefix_length in K.
    change (length (annotated 0 (codomain src))<=size (domain tgt)) in K; rewrite annotated_size in K;lia. }
  destruct (classify (codomain src) (domain tgt)); [reflexivity| |].
  - exfalso; apply (N (rank 0)), U; exact I.
  - exfalso; apply (N value), U; reflexivity.
Qed.

Definition job_index fs h count k i j :=
  let b:=body_size (nth i fs None) in let d:=dom_size (nth j fs None) in
  if b<=?h then Some k else if b<=?d then Some (count+big_number h fs j*length fs+i) else None.

Theorem batch_selection w top rows ends fs h rs k i j :
  layout rows ends fs -> PRAMNames.fits w (section_text rows) -> Forall (fun x=>snd x<top) rows ->
  i<length fs -> j<length fs -> nth_error rs k=Some (i,j) ->
  let v:=pair_value (nth i fs None) (nth j fs None) in
  match job_index fs h (length rs) k i j with
  | None=>v=Reject
  | Some a=>exists tr, nth_error (batch_traces w top rows ends fs h rs) a=Some tr /\ delivers tr v end.
Proof.
  intros A F D I J E v; pose proof (nth_error_nth' fs None I) as S; pose proof (nth_error_nth' fs None J) as T.
  pose proof (pair_cell w top rows ends fs (nth i fs None) (nth j fs None) A F D (member_read fs j)) as C.
  unfold job_index; destruct (Nat.leb_spec (body_size (nth i fs None)) h) as [L|L].
  - eexists; split; [apply site_trace; eassumption|]; exact (proj2 (proj2 (proj2 C))).
  - destruct (Nat.leb_spec (body_size (nth i fs None)) (dom_size (nth j fs None))) as [B|B].
    + eexists; split; [apply cached_trace; [exact S|exact T|lia]|].
      exact (proj2 (proj2 (proj2 C))).
    + unfold v; destruct (nth i fs None) as [f|],(nth j fs None) as [g|]; try reflexivity.
      apply excess_body; auto. apply (proj2 (A g (nth_error_In _ _ T))).
Qed.
