From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMParallelFrame RAMFrameLanes PRAMScan PRAMProgram PRAMClosed PRAMNames.
Import ListNotations.

(** The immediate parent is the last earlier record whose exclusive end
    still covers this lane. Shrinking backwards in blocks of sizes
    2^k locates it with a logarithmic number of constant-time reads. *)
Definition parent_of xs p i := p<i /\ i<ends xs p /\ forall j, p<j<i -> ends xs j <= i.
Definition mirror xs := map (fun r => S (length xs) - limit r) xs.
Lemma mirror_at xs i : i < length xs ->
  data (S (length xs)) (mirror xs) i = S (length xs) - ends xs i.
Proof.
  intros B; destruct (nth_error xs i) as [r|] eqn:E; [|apply nth_error_None in E;lia].
  unfold data,mirror,ends; rewrite E; rewrite (nth_indep _ _ 0) by (rewrite length_map;lia).
  rewrite (read_map _ _ r) by assumption; now rewrite (nth_error_nth xs i r E).
Qed.
Definition can_skip xs i at_ k :=
  (2^k <=? at_) && (length xs - i <? minimum (S (length xs)) (mirror xs) k (at_-2^k)).
Definition back xs i at_ k := if can_skip xs i at_ k then at_-2^k else at_.
Lemma skipping xs p i at_ k : parent_of xs p i -> i<length xs -> S p<=at_<=i ->
  (can_skip xs i at_ k = true <-> S p+2^k<=at_).
Proof.
  intros [P [V Q]] I B; unfold can_skip; rewrite andb_true_iff,Nat.leb_le,Nat.ltb_lt,minimum_spec.
  split.
  - intros [L R]; destruct (Nat.le_gt_cases (S p+2^k) at_); auto.
    specialize (R p ltac:(lia)); rewrite mirror_at in R by lia;lia.
  - intro L; split; [lia|]; intros j J; rewrite mirror_at by lia; specialize (Q j ltac:(lia));lia.
Qed.
Lemma shrink xs p i at_ k : parent_of xs p i -> i<length xs -> S p<=at_<=i -> at_ - S p < 2^(S k) ->
  S p<=back xs i at_ k<=i /\ back xs i at_ k - S p < 2^k.
Proof.
  intros X I B D; rewrite Nat.pow_succ_r' in D; pose proof (skipping _ _ _ _ k X I B) as E.
  unfold back; destruct (can_skip xs i at_ k); [assert (S p+2^k<=at_) by tauto|assert (~S p+2^k<=at_) by (intro H;apply E in H;discriminate)];lia.
Qed.
Fixpoint locate xs k (at_ : bank) : bank := match k with
  | 0 => at_ | S r => locate xs r (fun i => back xs i (at_ i) r) end.
Lemma locate_parent xs p i : parent_of xs p i -> i<length xs -> forall k at_,
  S p<=at_ i<=i -> at_ i - S p<2^k -> locate xs k at_ i = S p.
Proof.
  intros P I; induction k; intros at_ B D; cbn [locate]; [simpl in D;lia|].
  destruct (shrink xs p i (at_ i) k P I B D); apply IHk; assumption.
Qed.
Definition parents xs i := locate xs (scan_depth (length xs)) (fun j=>j) i - 1.
Theorem parent_lookup xs p i : i<length xs -> parent_of xs p i -> parents xs i = p.
Proof.
  intros I P; unfold parents; rewrite (locate_parent _ _ _ P I) by (pose proof (covers (length xs)); unfold parent_of in *; lia);lia.
Qed.

Definition mirror_stage xs := Stage (length xs) (banks (ends xs) empty)
  (Publish Lane (minusE (Const (S (length xs))) (ReadAt LeftBank Lane)))
  (data (S (length xs)) (mirror xs)).
Lemma mirror_legal xs : legal_stage (mirror_stage xs).
Proof.
  split; intros; [split;[assumption|]|assumption].
  change (data (S (length xs)) (mirror xs) i = S (length xs)-ends xs i); now apply mirror_at.
Qed.
Definition back_code n k :=
  let a := ReadAt LeftBank Lane in let j := minusE a (Const (2^k)) in
  Publish Lane (Select (ltE a (Const (2^k))) a
   (Select (ltE (minusE (Const n) Lane) (ReadAt RightBank j)) j a)).
Definition back_stage xs k at_ := Stage (length xs) (banks at_ (minimum (S (length xs)) (mirror xs) k))
  (back_code (length xs) k) (fun i=>back xs i (at_ i) k).
Lemma back_legal xs k at_ : legal_stage (back_stage xs k at_).
Proof.
  split; intros; [split;[assumption|]|assumption].
  cbn [back_stage output write_at local inputs back_code execute eval minusE ltE calculate banks fst snd]; unfold back,can_skip.
  destruct (Nat.ltb_spec0 (at_ i) (2^k)), (Nat.leb_spec0 (2^k) (at_ i)); try lia; cbn [Nat.b2n Nat.eqb andb];
    try reflexivity; match goal with |- context[length xs-i <? ?q] => destruct (length xs-i <? q) end; reflexivity.
Qed.
Fixpoint back_stages xs k at_ := match k with 0=>[]
  | S r=>back_stage xs r at_::back_stages xs r (fun i=>back xs i (at_ i) r) end.
Lemma back_cost xs k : forall at_,
  Forall legal_stage (back_stages xs k at_) /\ work (back_stages xs k at_) <= 40 * length xs * k /\
  span (back_stages xs k at_) <= 40*k.
Proof.
  induction k; intros at_; cbn [back_stages]; [split;[constructor|cbn;lia]|].
  set (next:=fun i=>back xs i (at_ i) k); specialize (IHk next) as [L [W S]].
  pose proof (stage_work_bound (back_stage xs k at_)); pose proof (stage_span_bound (back_stage xs k at_)).
  cbn [back_stage lanes local back_code budget expression_bound minusE ltE Nat.max Nat.add] in H,H0.
  split; [constructor; auto using back_legal|].
  change (stage_work (back_stage xs k at_)+work (back_stages xs k next)<=40*length xs*Datatypes.S k /\
    stage_span (back_stage xs k at_)+span (back_stages xs k next)<=40*Datatypes.S k);nia.
Qed.
Definition parent_stages xs :=
  let r:=scan_depth (length xs) in mirror_stage xs ::
  min_stages (S (length xs)) (mirror xs) r ++ back_stages xs r (fun i=>i) ++
  [Stage (length xs) (banks (locate xs r (fun i=>i)) empty)
    (Publish Lane (minusE (ReadAt LeftBank Lane) (Const 1))) (parents xs)].
Theorem parent_construction xs :
  let n:=length xs in let r:=scan_depth n in let s:=parent_stages xs in
  Forall legal_stage s /\ work s <= 100*n*(r+1) /\ span s <= 100*(r+1).
Proof.
  cbn zeta; unfold parent_stages; set (n:=length xs); set (r:=scan_depth n); set (last:=Stage _ _ _ (parents xs)).
  pose proof (min_construction (S n) (mirror xs) r) as [A [B C]]; assert (M: length (mirror xs)=n) by (unfold mirror,n;apply length_map); rewrite M in B.
  pose proof (back_cost xs r (fun i=>i)) as [L [W T]]; fold n in W.
  assert (F : legal_stage last) by (split;intros; [split;[assumption|reflexivity]|assumption]).
  split; [constructor;[apply mirror_legal|rewrite !Forall_app;intuition auto using Forall_cons,Forall_nil]|].
  pose proof (stage_work_bound (mirror_stage xs)); pose proof (stage_span_bound (mirror_stage xs)).
  pose proof (stage_work_bound last); pose proof (stage_span_bound last).
  cbn [last mirror_stage lanes local budget expression_bound minusE Nat.add] in H,H0,H1,H2; fold n in H,H1.
  set (levels:=min_stages (S n) (mirror xs) r) in *.
  set (backward:=back_stages xs r (fun i=>i)) in *.
  change (stage_work (mirror_stage xs)+work (levels++backward++[last])<=100*n*(r+1) /\
    stage_span (mirror_stage xs)+span (levels++backward++[last])<=100*(r+1)).
  rewrite !work_app,!span_app; cbn [work span fold_right]; fold (work levels) (work backward) (span levels) (span backward).
  fold levels in B;nia.
Qed.

Definition tight xs start stop := forall j, start<=j<stop -> ends xs j <= stop.
Lemma parsed_tight :
 (forall k p src stop tail, parses k p src stop tail -> forall xs,
    p <= length xs -> skipn p xs = src -> tight xs p stop) /\
 (forall ks p src stop tail, parse_children ks p src stop tail -> forall xs,
    p <= length xs -> skipn p xs = src -> tight xs p stop).
Proof.
  destruct serial_info as [node_info child_info]; apply parse_ind.
  - intros k p t stop src tail K P IH xs B E; destruct (cursor_cons _ _ _ _ E) as [N [C J]].
    specialize (IH xs J C); intros j I; destruct (Nat.eq_dec j p) as [->|D].
    + unfold ends; now rewrite N.
    + apply IH;lia.
  - intros p src xs B E j J;lia.
  - intros k ks p src mid rest stop tail P IH Q J xs B E.
    destruct (node_info _ _ _ _ _ P xs B E) as [_ [M [V _]]].
    destruct (child_info _ _ _ _ _ Q xs ltac:(lia) V) as [_ [K _]].
    specialize (IH xs B E); specialize (J xs ltac:(lia) V); intros j I.
    destruct (Nat.lt_ge_cases j mid); [specialize (IH j ltac:(lia));lia|apply J;lia].
Qed.
Definition framed_region xs := region xs 0 (length xs).
Lemma every_record k xs : framed k xs = true -> framed_region xs.
Proof.
  intros F; apply framing_exact in F as [stop P].
  destruct (proj1 serial_info _ _ _ _ _ P xs ltac:(lia) eq_refl) as [_ [B [E R]]].
  apply (f_equal (@length _)) in E; rewrite length_skipn in E; cbn [length] in E.
  unfold framed_region; replace (length xs) with stop by lia;exact R.
Qed.
Fixpoint children xs ks start := match ks with
  | []=>[] | k::ks=> match header xs k start with None=>[] | Some e=>start::children xs ks e end end.
Lemma children_parents xs : framed_region xs -> forall ks start stop p,
  walk xs ks start = Some stop -> p<start -> stop<=ends xs p ->
  (forall z, p<z<start -> ends xs z <= start) ->
  forall j, In j (children xs ks start) -> parent_of xs p j.
Proof.
  intro F; induction ks; intros start stop p W P E Q j J; [contradiction|].
  cbn [walk] in W; cbn [children] in J.
  destruct (header xs a start) as [mid|] eqn:C; [|discriminate].
  pose proof (local_serial _ F _ _ _ C) as S.
  pose proof (proj1 parsed_tight _ _ _ _ _ S xs ltac:(apply header_spec in C as [? [_ [_ M]]];lia) eq_refl) as T.
  pose proof C as HC; apply header_spec in HC as [t [N [_ M]]].
  assert (Wspan : parse_children ks mid (skipn mid xs) stop (skipn stop xs)).
  { eapply walk_children; [intros; eapply local_serial; eauto|exact W]. }
  destruct (proj2 serial_info _ _ _ _ _ Wspan xs ltac:(lia) eq_refl) as [_ [U _]].
  destruct J as [<-|J]; [split;[lia|];split;[lia|exact Q]|].
  apply (IHks mid stop p W ltac:(lia) E); auto.
  intros z Z; destruct (Nat.lt_ge_cases z start); [specialize (Q z ltac:(lia));lia|apply T;lia].
Qed.
Lemma parent_direct_child xs k p stop t j :
  framed_region xs -> header xs k p = Some stop -> nth_error xs p = Some (Cell (Some t) stop) ->
  In j (children xs (snd (layout t)) (S p)) -> parents xs j = p.
Proof.
  intros F H N C; pose proof H as B; apply header_spec in B as [_ [_ [_ B]]].
  pose proof (F p ltac:(lia)) as W; unfold local_ok in W; rewrite N in W;
    destruct (walk xs (snd (layout t)) (S p)) as [u|] eqn:E; [|discriminate].
  apply Nat.eqb_eq in W; subst u.
  assert (D : ends xs p = stop) by (unfold ends;now rewrite N).
  assert (P : parent_of xs p j) by (eapply children_parents; [apply F|exact E|lia|lia|intros;lia|exact C]).
  apply parent_lookup; [unfold parent_of in P;lia|exact P].
Qed.
