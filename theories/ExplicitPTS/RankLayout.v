From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat Arith.Compare_dec List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMParallelFrame RAMParents
  RAMFrameLanes RAMAncestors PRAMScan PRAMProgram CompactRecords CompactMachine CompactViews ClosedTarget ParallelJudgments ParallelRanks.
Import ListNotations.

(** Consecutive explicit products form a forest on physical record addresses.
    An opening occupies the product's own slot. A closer occupies the slot
    just before the second child's own event. *)
Definition is_product xs p := tags xs p =? opcode ePi.
Definition rank_parent xs i :=
  if is_product xs (parents xs i) then parents xs i else i.
Definition owner xs := jump (rank_parent xs) (scan_depth (length xs)).
Definition closer xs i := (0 <? i) && is_product xs (parents xs i) && negb (i =? S (parents xs i)).
Definition link xs := Stage (length xs) (banks (parents xs) (tags xs))
  (Publish Lane (Select (eqE (ReadAt RightBank (ReadAt LeftBank Lane)) (Const (opcode ePi)))
    (ReadAt LeftBank Lane) Lane)) (rank_parent xs).
Lemma link_legal xs : legal_stage (link xs).
Proof.
  split; intros; [split;[assumption|]|assumption].
  change (rank_parent xs i = if Nat.b2n (is_product xs (parents xs i)) =? 0 then i else parents xs i).
  unfold rank_parent;destruct (is_product xs (parents xs i));reflexivity.
Qed.
Definition grouping xs := let n:=length xs in link xs::traversal (rank_parent xs) (fun _=>0) n (scan_depth n).
Theorem grouping_cost xs : let n:=length xs in let r:=scan_depth n in
  Forall legal_stage (grouping xs) /\ work (grouping xs)<=20*n*(1+r) /\ span (grouping xs)<=20*(1+r).
Proof.
  intros n r;destruct (traversal_bounds (rank_parent xs) (fun _=>0) n r) as [L [W T]].
  pose proof (stage_work_bound (link xs));pose proof (stage_span_bound (link xs)).
  cbn [lanes PRAMProgram.local link eqE budget expression_bound Nat.max Nat.add] in H,H0.
  unfold grouping;fold n r;split;[constructor;auto using link_legal|].
  rewrite work_cons,span_cons;unfold n in *;nia.
Qed.
Lemma rank_parent_le xs i : rank_parent xs i<=i.
Proof. unfold rank_parent;destruct (is_product _ _);auto using parent_in_range. Qed.
Lemma rooted P : (forall i,P i<=i) -> forall i,exists r k, k<=i /\ route P (fun _=>0) i r k 0.
Proof.
  intros D;induction i as [i IH] using (well_founded_induction lt_wf).
  destruct (Nat.eq_dec (P i) i) as [E|N];[exists i,0;split;[lia|now constructor]|].
  destruct (IH (P i) ltac:(pose proof (D i);lia)) as [u [k [L R]]].
  exists u,(S k);split;[pose proof (D i);lia|exact (upstream P (fun _=>0) i u k 0 R)].
Qed.
Lemma owner_le xs i : owner xs i<=i.
Proof.
  unfold owner;rewrite jumping;generalize (2^scan_depth (length xs));intro b;revert i;
  induction b;intros;cbn [steps];[lia|eapply Nat.le_trans;[apply IHb|apply rank_parent_le]].
Qed.
Lemma owner_law xs i : i<length xs -> owner xs i=if is_product xs (parents xs i) then owner xs (parents xs i) else i.
Proof.
  intro I;destruct (is_product xs (parents xs i)) eqn:E.
  - assert (V:rank_parent xs i=parents xs i) by (unfold rank_parent;now rewrite E).
    destruct (rooted _ (rank_parent_le xs) (parents xs i)) as [a [k [L R]]].
    destruct (Nat.eq_dec i 0) as [->|N];[now rewrite parents_zero|].
    pose proof (parent_lt xs i ltac:(lia));pose proof (ancestors_exact _ _ (length xs) _ _ _ _ R ltac:(lia)) as [A _].
    rewrite <-V in R;pose proof (ancestors_exact _ _ (length xs) _ _ _ _ (upstream _ _ i _ _ _ R) ltac:(lia)) as [B _].
    unfold owner;congruence.
  - apply (proj1 (ancestors_exact _ _ (length xs) _ _ _ _ (stationary (rank_parent xs) (fun _=>0) i
       ltac:(unfold rank_parent;now rewrite E) eq_refl) ltac:(lia))).
Qed.
Definition pi_tag t:=match t with ePi=>true|_=>false end.
Lemma pi_at xs p x : placed xs p x -> is_product xs p=pi_tag (top x).
Proof. intro X;unfold is_product,tags;rewrite (located_head _ _ _ X);destruct (top x);reflexivity. Qed.
Lemma child_law xs p x j : framed_region xs -> shape x -> placed xs p x ->
  In j (starts (S p) (children_of x)) -> j<length xs ->
  owner xs j = if pi_tag (top x) then owner xs p else j.
Proof. intros F S X M B;rewrite owner_law by auto;rewrite (direct _ _ _ _ F S X M);now rewrite pi_at with (x:=x). Qed.

Definition add_slot xs (stop_rank:nat->option nat) group i :=
  if owner xs i =? group then
    (if closer xs i then [up] else []) ++ [if is_product xs i then down else number (stop_rank i)]
  else [].
Definition after xs T g p w := flat_map (add_slot xs T g) (seq p w).
Definition core xs T p w :=
  (if is_product xs p then down else number (T p)) :: after xs T (owner xs p) (S p) (w-1).
Lemma after_app xs T g p a b : after xs T g p (a+b)=after xs T g p a++after xs T g (p+a) b.
Proof. unfold after;now rewrite seq_app,flat_map_app. Qed.
Lemma after_zero xs T g p w : (forall j,p<=j<p+w -> owner xs j<>g) -> after xs T g p w=[].
Proof.
  intro H;unfold after;
  revert p H;induction w;intros p H;[reflexivity|];cbn [seq flat_map];unfold add_slot at 1;
    rewrite (proj2 (Nat.eqb_neq _ _) (H p ltac:(lia)));cbn [app];apply IHw;intros;apply H;lia.
Qed.
Definition descendants xs p x := forall i,p<i<p+nodes x ->
  (pi_tag (top x)=true /\ owner xs i=owner xs p) \/ p<owner xs i.
Fixpoint extent ts:=match ts with []=>0 | t::ts=>nodes t+extent ts end.
Lemma fields_extent x : nodes x=S (extent (children_of x)).
Proof. destruct x;cbn [extent nodes children_of];lia. Qed.
Definition subproof xs x := forall p, shape x -> placed xs p x -> descendants xs p x.
Lemma descend_fields xs (pi:bool) root ts : Forall (subproof xs) ts -> Forall shape ts ->
  forall s,root<s -> situated xs s ts ->
  (forall j, In j (starts s ts) -> j<length xs -> owner xs j=if pi then owner xs root else j) ->
  forall i,s<=i<s+extent ts -> (pi=true /\ owner xs i=owner xs root) \/ root<owner xs i.
Proof.
  intros IH;induction IH as [|x ts H R J];intros Shapes s RS C K i I;cbn [extent] in I;[lia|].
  inversion Shapes as [|? ? SX SS];subst;destruct C as [X C].
  destruct (lt_dec i (s+nodes x)) as [B|B].
  - assert (L : owner xs s = if pi then owner xs root else s).
    { apply K;[now left|pose proof (located_size _ _ _ X);pose proof (nonempty_size x);lia]. }
    assert (O : owner xs i=owner xs s \/ s<owner xs i).
    { destruct (Nat.eq_dec i s) as [->|N];[now left|].
      destruct (H s SX X i ltac:(lia));tauto. }
    destruct pi;destruct O;[left;split;congruence|right;lia|right;lia|right;lia].
  - apply (J SS (s+nodes x));[lia|exact C| |lia].
    intros;apply K;[now right|assumption].
Qed.
Theorem owner_descendants xs : framed_region xs -> forall x,subproof xs x.
Proof.
  intro F;induction x;intros p S X;intros i I.
  all: match type of X with placed _ _ ?t =>
    assert (K:Forall (subproof xs) (children_of t)) by (cbn [children_of];repeat (first [assumption | constructor]));
    rewrite fields_extent in I;apply (descend_fields xs (pi_tag (top t)) p (children_of t) K (proj2 (fields_shape _ S)) (Datatypes.S p) ltac:(lia) (children_placed _ _ _ X)); try lia end.
  all: try solve [intros;eapply child_law;eauto].
Qed.

Definition boundary_ok (T:nat->option nat) p c h L G := T p=demand_rank (materialize (classifier (plan_code c h L G))).
Definition node_ok xs T p c h L G :=
  core xs T p (nodes (proof_node c))=events (rank_expression (classifier (plan_code c h L G))).
Lemma terminal_core xs T p x : framed_region xs -> shape x -> placed xs p x -> pi_tag (top x)=false ->
  core xs T p (nodes x)=[number (T p)].
Proof.
  intros F S X P;unfold core;rewrite (pi_at _ _ _ X),P.
  rewrite after_zero;[reflexivity|]. intros j B;pose proof (nonempty_size x);
    destruct (owner_descendants xs F x p S X j ltac:(lia)) as [[E _]|G];[congruence|pose proof (owner_le xs p);lia].
Qed.
Lemma after_head xs T p w : 0<w ->
  after xs T (owner xs p) p w=(if closer xs p then [up] else [])++core xs T p w.
Proof.
  destruct w;[lia|];intro _H;unfold after,core;cbn [seq flat_map];unfold add_slot at 1;rewrite Nat.eqb_refl;replace (S w-1) with w by lia.
  destruct (closer xs p);reflexivity.
Qed.
Lemma product_core xs T p a b : framed_region xs -> shape (binary ePi a b) -> placed xs p (binary ePi a b) ->
  core xs T p (nodes (binary ePi a b))=
    down :: core xs T (S p) (nodes a) ++ up :: core xs T (S p+nodes a) (nodes b).
Proof.
  intros F S X;pose proof (children_placed _ _ _ X) as [A [B _]].
  pose proof (nonempty_size a);pose proof (nonempty_size b);pose proof (located_size _ _ _ X).
  assert (M: parents xs (Datatypes.S p)=p /\ parents xs (Datatypes.S p+nodes a)=p).
  { split; eapply (direct _ _ _ _ F S X);cbn;auto. }
  destruct M as [M N]. pose proof (pi_at xs p _ X) as P;cbn [pi_tag top] in P.
  assert (J:owner xs (Datatypes.S p)=owner xs p /\ owner xs (Datatypes.S p+nodes a)=owner xs p).
  { split;rewrite owner_law by (cbn [nodes] in *;lia);rewrite ?M,?N,P;reflexivity. }
  destruct J as [J K];unfold core at 1;rewrite P;cbn [nodes Nat.sub];rewrite Nat.sub_0_r,after_app.
  rewrite <-J at 1;rewrite after_head by auto;rewrite <-K at 1;rewrite after_head by auto.
  assert (C:closer xs (Datatypes.S p)=false) by (unfold closer;rewrite M,P,Nat.eqb_refl;reflexivity).
  assert (D:closer xs (Datatypes.S p+nodes a)=true).
  { unfold closer;rewrite N,P,(proj2 (Nat.ltb_lt 0 (Datatypes.S p+nodes a)) ltac:(lia)),(proj2 (Nat.eqb_neq (Datatypes.S p+nodes a) (Datatypes.S p)) ltac:(lia));reflexivity. }
  now rewrite C,D.
Qed.
