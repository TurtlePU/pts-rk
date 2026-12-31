From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl.
From PTSrk.ExplicitPTS Require BatchMemory Routing SortingNetwork.
Import ListNotations.

Lemma joined_copy t : copyable t -> exists d v,
  trace (Job (Local Dup) t []) d v [t;t] /\ d<=3*height t /\ v<=3*agents t.
Proof.
  induction 1; try solve [exists 1,1;split;[eapply job;[reflexivity|constructor]|cbn;lia]].
  all: try solve [destruct IHcopyable as [d [v [T [D V]]]];
    exists (S (S (d+0))),(S (S (v+0))); split;
    [eapply job; [reflexivity|]; eapply wait_trace; [exact T|reflexivity|constructor]|
     cbn [height agents];lia]].
  all: destruct IHcopyable1 as [d [v [T [D V]]]], IHcopyable2 as [e [u [R [E U]]]].
  - destruct (join_trace Fork2 _ _ _ _ T _ _ _ _ _ R eq_refl) as [dj [J B]].
    exists (S dj),(S (2+v+u));split;[eapply job;[reflexivity|exact J]|cbn [height agents];lia].
  - destruct (join_trace Cell2 _ _ _ _ T _ _ _ _ _ R eq_refl) as [dj [J B]].
    exists (S dj),(S (2+v+u));split;[eapply job;[reflexivity|exact J]|cbn [height agents];lia].
Qed.
Lemma joined_erase t : copyable t -> exists d v,
  trace (Job (Local Erase) t []) d v [] /\ d<=3*height t /\ v<=3*agents t.
Proof.
  induction 1; try solve [exists 1,1;split;[eapply job;[reflexivity|constructor]|cbn;lia]].
  all: try solve [destruct IHcopyable as [d [v [T [D V]]]];
    exists (S d),(S v);split;[eapply job;[reflexivity|exact T]|cbn [height agents];lia]].
  all: destruct IHcopyable1 as [d [v [T [D V]]]], IHcopyable2 as [e [u [R [E U]]]];
    destruct (join_trace EmptyPair _ _ _ _ T _ _ _ _ _ R eq_refl) as [dj [J B]];
    exists (S dj),(S (2+v+u));split;[eapply job;[reflexivity|exact J]|cbn [height agents];lia].
Qed.

Definition optional {A} (f:A->tree) (v:option A) := match v with Some x => Leaf (f x) | None => Nil end.
Definition fits {A} (f:A->tree) m := forall a, copyable (optional f a) /\ height (optional f a)<=m /\ agents (optional f a)<=m.
Definition unit_cost m := 3*m+8.

Lemma fill_leaf {A} (f:A->tree) m : fits f m -> forall a x,
  exists d v, trace (Job Fill (Leaf (optional f x)) [optional f a]) d v
    [Leaf (optional f (BatchMemory.newer a x))] /\ d<=unit_cost m /\ v<=unit_cost m.
Proof.
  intros Fits a [x|].
  - destruct (Fits a) as [Ok [H S0]],(joined_erase _ Ok) as [d [v [T [D V]]]].
    exists (S(S(S(d+0)))),(S(S(S(v+0))));split.
    + do 2 (eapply job;[reflexivity|]);eapply wait_trace;[exact T|reflexivity|constructor].
    + unfold unit_cost;lia.
  - exists 2,2;split;[do 2 (eapply job;[reflexivity|]);constructor|unfold unit_cost;lia].
Qed.
Lemma fill_fork init m l r a b dl vl dr vr :
  copyable init -> height init<=m -> agents init<=m ->
  trace (Job Fill l [init]) dl vl [a] -> trace (Job Fill r [init]) dr vr [b] ->
  exists d v, trace (Job Fill (Fork l r) [init]) d v [Fork a b] /\
    d<=unit_cost m+Nat.max dl dr /\ v<=unit_cost m+vl+vr.
Proof.
  intros Ok H S0 L R;destruct (joined_copy _ Ok) as [dc [vc [C [D V]]]].
  destruct (join_trace Fork1 _ _ _ _ L _ _ _ _ _ R eq_refl) as [dj [J B]].
  eexists; eexists;split.
  - eapply job;[reflexivity|];eapply wait_trace;[exact C|reflexivity|exact J].
  - unfold unit_cost;lia.
Qed.
Fixpoint bmap {A B h} (f:A->B) (t:Routing.bank A h) : Routing.bank B h :=
  match t with Routing.lane a => Routing.lane (f a) | Routing.fork l r => Routing.fork (bmap f l) (bmap f r) end.
Lemma fill_bank {A} (f:A->tree) m : fits f m -> forall h (t:Routing.bank (option A) h) a,
  exists d v, trace (Job Fill (encode (optional f) t) [optional f a]) d v
    [encode (optional f) (bmap (BatchMemory.newer a) t)] /\
    d<=unit_cost m*S h /\ v+unit_cost m<=2^S h*unit_cost m.
Proof.
  intros Fits h t; induction t;intros init.
  - destruct (fill_leaf f m Fits init a) as [d [v [T [D V]]]];exists d,v;split;[exact T|change (d<=unit_cost m*1 /\ v+unit_cost m<=2*unit_cost m);lia].
  - destruct (IHt1 init) as [dl [vl [L [Dl Vl]]]], (IHt2 init) as [dr [vr [R [Dr Vr]]]].
    destruct (Fits init) as [Ok [H S0]].
    destruct (fill_fork _ _ _ _ _ _ _ _ _ _ Ok H S0 L R) as [d [v [T [D V]]]].
    exists d,v;split;[exact T|]. rewrite (Nat.pow_succ_r' 2 (S h)), Nat.mul_succ_r;split;nia.
Qed.

Fixpoint scan {A h} (t:Routing.bank (option A) h) : Routing.bank (option A) h * option A :=
  match t with Routing.lane x => (Routing.lane x,x)
  | Routing.fork l r => let '(a,lc):=scan l in let '(b,rc):=scan r in
    (Routing.fork a (bmap (BatchMemory.newer lc) b),BatchMemory.newer lc rc) end.
Fixpoint depth m h := match h with 0 => unit_cost m
  | S k => depth m k+unit_cost m*(k+3)+10 end.
Fixpoint work m h := match h with 0 => unit_cost m
  | S k => 2*work m k+2^S k*unit_cost m+2*unit_cost m+10 end.

Theorem propagation_trace {A} (f:A->tree) m : fits f m -> forall h (t:Routing.bank (option A) h),
  exists d v, trace (Job Propagate (encode (optional f) t) []) d v
    [encode (optional f) (fst (scan t));optional f (snd (scan t))] /\
  d<=depth m h /\ v<=work m h.
Proof.
  intros Fits h t; induction t as [x|h l L r R].
  - destruct (Fits x) as [Ok [H S0]],(joined_copy _ Ok) as [dc [vc [C [D V]]]].
    eexists; eexists; split;[eapply job;[reflexivity|];eapply wait_trace;[exact C|reflexivity|constructor]|
      cbn [depth work];unfold unit_cost;lia].
  - destruct L as [dl [vl [Tl [Dl Vl]]]], R as [dr [vr [Tr [Dr Vr]]]].
    cbn [scan]; destruct (scan l) as [a lc] eqn:Sl, (scan r) as [b rc] eqn:Sr.
    cbn [fst snd] in *.
    destruct (join_trace Stash _ _ _ _ Tl _ _ _ _ _ Tr eq_refl) as [dj [J Dj]].
    destruct (fill_bank f m Fits _ b lc) as [db [vb [Fb [Db Vb]]]].
    destruct (fill_leaf f m Fits lc rc) as [dc [vc [Fc [Dc Vc]]]].
    destruct (Fits lc) as [Ok [H S0]].
    destruct (fill_fork _ _ _ _ _ _ _ _ _ _ Ok H S0 Fb Fc) as [df [vf [F [Df Vf]]]].
    eexists; eexists;split.
    + eapply job;[reflexivity|]. eapply wait_trace; [exact J|reflexivity|].
      do 2 (eapply job;[reflexivity|]). eapply wait_trace; [exact F|reflexivity|].
      do 2 (eapply job;[reflexivity|]);constructor.
    + cbn [depth work]. replace (unit_cost m*(h+3)) with (unit_cost m*S h+2*unit_cost m) by nia.
      split;lia.
Qed.

Lemma bmap_read {A B h} (f:A->B) (t:Routing.bank A h) : forall i,
  SortingNetwork.read (bmap f t) i = f (SortingNetwork.read t i).
Proof. induction t; cbn [bmap SortingNetwork.read]; intros; auto;destruct (_ <? _);auto. Qed.
Lemma segment_congr {A} (f g:nat->option A) s t n :
  (forall i, i<n->f (s+i)=g(t+i)) -> BatchMemory.segment f s n=BatchMemory.segment g t n.
Proof. induction n;intros E;cbn [BatchMemory.segment];auto;rewrite IHn by (intros;apply E;lia);rewrite E by lia;reflexivity. Qed.
Lemma scan_values {A h} (t:Routing.bank (option A) h) :
  let '(out,last):=scan t in
  last=BatchMemory.segment (SortingNetwork.read t) 0 (2^h) /\
  (forall i,i<2^h -> SortingNetwork.read out i=BatchMemory.segment (SortingNetwork.read t) 0 (S i)).
Proof.
  induction t as [x|h l L r R].
  - cbn [scan SortingNetwork.read BatchMemory.segment];destruct x;split;auto;
      intros i I;change (i<1) in I;replace i with 0 by lia;reflexivity.
  - cbn [scan]. destruct (scan l) as [a lc],(scan r) as [b rc].
    destruct L as [Lc L],R as [Rc R];set (n:=2^h).
    assert (Left:forall j,j<=n -> BatchMemory.segment (SortingNetwork.read (Routing.fork l r)) 0 j
      =BatchMemory.segment (SortingNetwork.read l) 0 j).
    { intros j J;apply segment_congr;intros i I;cbn [Nat.add];rewrite SortingNetwork.read_l;[reflexivity|lia]. }
    assert (Right:forall j,j<=n -> BatchMemory.segment (SortingNetwork.read (Routing.fork l r)) n j
      =BatchMemory.segment (SortingNetwork.read r) 0 j).
    { intros j J;apply segment_congr;intros i I;cbn [Nat.add];rewrite Nat.add_comm;apply SortingNetwork.read_r. }
    split.
    + rewrite Nat.pow_succ_r';fold n. replace (2*n) with (n+n) by lia.
      rewrite BatchMemory.segment_split,Left,Right by lia;now rewrite Lc,Rc.
    + intros i I;rewrite Nat.pow_succ_r' in I;fold n in I. destruct (Nat.lt_ge_cases i n).
      * rewrite SortingNetwork.read_l,Left,L by lia;reflexivity.
      * set (j:=i-n). assert (J:j<n) by (unfold j;lia).
        replace i with (j+2^h) at 1 by (fold n;unfold j;lia).
        rewrite SortingNetwork.read_r,bmap_read,R by assumption.
        replace (S i) with (n+S j) by (unfold j;lia).
        rewrite BatchMemory.segment_split,Left,Right by lia;now rewrite Lc.
Qed.
Theorem newest_at_lane {A h} (t:Routing.bank (option A) h) i : i<2^h ->
  SortingNetwork.read (fst (scan t)) i = BatchMemory.propagation (SortingNetwork.read t) h i.
Proof.
  intros I;rewrite BatchMemory.propagation_exact by assumption.
  pose proof (scan_values t) as E; destruct (scan t); cbn;destruct E as [_ ->];auto using BatchMemory.segment_zero.
Qed.
Theorem propagation_budget m h :
  depth m h <= (h+1)*(h+3)*(unit_cost m+10) /\
  work m h + 2*unit_cost m +10 <= (h+1)*(4*unit_cost m+10)*2^h.
Proof.
  induction h as [|h [D V]];[cbn [depth work Nat.pow]; unfold unit_cost; nia|].
  cbn [depth work];rewrite Nat.pow_succ_r';split;[clear -D;nia|clear -V;nia].
Qed.
