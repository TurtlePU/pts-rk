From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetALU NetControl NetPropagate NetBatch NetGates NetCircuit.
From PTSrk.ExplicitPTS Require Import Routing SortingNetwork.
Import ListNotations.

Fixpoint instructions p := match p with Op _=>1|Seq a b|Par a b=>1+instructions a+instructions b end.
Definition wire_depth h w:=100*(h+w+20).
Definition wire_size h w:=100*(h+w+20)*2^h.
Definition lane_cost h w:=arithmetic_bound w+20*(h+w+3)+20.
Definition unit_span h w :=
  20+3*wire_depth h w+4*S h+(h+1)*(3*(w+1)+6)+3*h+lane_cost h w+
  fetch_span h w+sort_span w h+3*w+3*h.
Definition unit_work h w :=
  20+3*wire_size h w+6*2^h+(3*(w+1)+6)*2^(S h)+(lane_cost h w+5)*2^h+
  fetch_work h w + sort_work w h+(3*w+9)*2^h.
Definition executes h w p x y := exists d v,NetCircuit.runs (Begin p x) d v y /\
  d<=instructions p*unit_span h w /\ v<=instructions p*unit_work h w.
Definition fits_wire h w x := copyable x /\ height x<=wire_depth h w /\ agents x<=wire_size h w.

Lemma charge h w g x y d v : NetCircuit.runs (Begin(Op g)x) d v y ->
  d<=unit_span h w ->v<=unit_work h w -> executes h w (Op g)x y.
Proof. intros;eexists;eexists;split;[eassumption|cbn [instructions];lia]. Qed.
Lemma credit_seq h w p q x y z : executes h w p x y -> executes h w q y z ->
  executes h w (Seq p q) x z.
Proof.
  intros [d [v [P [D V]]]] [e [u [Q [E U]]]]. eexists;eexists;split;[exact(seq_run _ _ _ _ _ _ _ _ _ P Q)|].
  cbn [instructions];rewrite !Nat.mul_add_distr_r.
  assert (2<=unit_span h w /\ 2<=unit_work h w) by (unfold unit_span,unit_work;lia). lia.
Qed.
Lemma credit_fan h w p q x y z : fits_wire h w x -> executes h w p x y ->executes h w q x z ->
  executes h w (fan p q) x (Cell y z).
Proof.
  intros [C [HC AC]] [d [v [P [D V]]]] [e [u [Q [E U]]]].
  destruct (fan_run _ _ _ _ _ _ _ _ _ C P Q) as [f [b [F [B T]]]].
  eexists;eexists;split;[exact F|cbn [fan instructions];rewrite !Nat.mul_add_distr_r].
  assert (3*height x+8<=unit_span h w /\ 3*agents x+8<=unit_work h w)
    by (unfold unit_work,unit_span;lia). lia.
Qed.
Lemma credit_id h w x : executes h w (Op Identity)x x.
Proof. eapply charge;[apply primitive;constructor|unfold unit_span;lia|unfold unit_work;lia]. Qed.
Lemma credit_left h w l r : fits_wire h w r -> executes h w (Op Left)(Cell l r) l.
Proof.
  intros [C [H A]];destruct(joined_erase _ C) as [d [v [E [D V]]]].
  eapply charge;[eapply op_external;[reflexivity|eapply job;[reflexivity|];eapply wait_trace;[exact E|reflexivity|constructor]|reflexivity]|
    unfold unit_span;lia|unfold unit_work;lia].
Qed.
Lemma credit_right h w l r : fits_wire h w l ->executes h w (Op Right)(Cell l r) r.
Proof.
  intros [C [H A]];destruct(joined_erase _ C) as [d [v [E [D V]]]].
  eapply charge;[eapply op_external;[reflexivity|eapply job;[reflexivity|];eapply wait_trace;[exact E|reflexivity|constructor]|reflexivity]|
    unfold unit_span;lia|unfold unit_work;lia].
Qed.
Lemma credit_drop h w t : fits_wire h w t -> executes h w (Op Drop)t Nil.
Proof.
  intros [C [H A]];destruct(joined_erase _ C) as [d [v [E [D V]]]].
  eapply charge;[eapply op_external;[reflexivity|eapply wait_trace;[exact E|reflexivity|constructor]|reflexivity]|
    unfold unit_span;lia|unfold unit_work;lia].
Qed.
Lemma credit_zip {A B} h w (f:A->tree)(g:B->tree)(x:bank A h)(y:bank B h) :
  executes h w (Op PairLanes) (Cell (encode f x)(encode g y))
    (encode (fun p=>Cell(f(fst p))(g(snd p))) (zip x y)).
Proof.
  destruct(zip_trace f g x y) as [d [v [T [D V]]]].
  eapply charge;[eapply op_external;[reflexivity|eapply job;[reflexivity|exact T]|reflexivity]|
    unfold unit_span;lia|unfold unit_work;lia].
Qed.
Lemma credit_literal h w xs t : fits_wire h w t ->executes h w (Op(Literal xs)) t (stream xs).
Proof.
  intros [C [H A]];destruct(joined_erase _ C) as [d [v [E [D V]]]].
  eapply charge;[eapply op_external;[reflexivity|eapply wait_trace;[exact E|reflexivity|constructor]|reflexivity]|
    unfold unit_span;lia|unfold unit_work;lia].
Qed.
Lemma bank_size_on {A} h (f:A->tree)(t:bank A h) cap : (forall i,i<2^h->physical cap (f(read t i))) ->
  copyable(encode f t) /\ height(encode f t)<=h+cap+1 /\ agents(encode f t)+1<=(cap+2)*2^h.
Proof.
  induction t;intros F.
  - destruct(F 0 ltac:(cbn;lia)) as [C A0];cbn [read] in C,A0;pose proof(height_size _ C);cbn [encode].
    split;[now constructor|cbn [height agents Nat.pow];lia].
  - assert (L:forall i,i<2^h ->physical cap (f(read t1 i))).
    { intros i I;specialize(F i ltac:(rewrite Nat.pow_succ_r';lia));now rewrite read_l in F by lia. }
    assert (R:forall i,i<2^h ->physical cap (f(read t2 i))).
    { intros i I;specialize(F (i+2^h) ltac:(rewrite Nat.pow_succ_r';lia));now rewrite read_r in F. }
    destruct (IHt1 L) as [C1 [D1 W1]], (IHt2 R) as [C2 [D2 W2]].
    cbn [encode];split;[now constructor|cbn [height agents];rewrite Nat.pow_succ_r';split;[lia|nia]].
Qed.

Lemma credit_map {A B} h w m (f:A->tree) (g:B->tree) (R:A->B->Prop)(t:bank A h) :
  (forall i,i<2^h ->exists y d v,NetControl.trace (cell_operation m (f(read t i))) d v [g y] /\
    R (read t i) y /\ d<=lane_cost h w /\ v<=lane_cost h w) ->
  exists (out:bank B h),executes h w (Op(MapOp m))(encode f t)(encode g out) /\
    forall i,i<2^h->R(read t i)(read out i).
Proof.
  intro P;destruct(map_relation _ _ _ _ _ _ _ P) as [out [d [v [T [Q [D V]]]]]].
  exists out;split;[|exact Q]. eapply charge;[eapply op_external;[reflexivity|exact T|reflexivity]|
  unfold unit_span;lia|unfold unit_work;lia].
Qed.
Lemma credit_const h w xs (t:bank (list bool) h) : length xs<=w -> NetAccess.bounded_bits w t ->
  executes h w (Op(BroadcastWord xs))(encode stream t)(encode stream(bmap (fun _=>xs)t)).
Proof.
  intros X W;set(f:=fun bs:list bool=>stream(firstn w bs)).
  assert (F:forall a,physical (w+1)(f a)).
  { intros;destruct(stream_size(firstn w a)) as [C B];unfold physical,f;split;[exact C|rewrite B,length_firstn;lia]. }
  destruct (stream_size xs) as [C A].
  destruct(broadcast_bank f t (stream xs) (w+1) ltac:(split;[exact C|lia]) F) as [d [v [T [D V]]]].
  assert (Eq:encode f t=encode stream t) by
    (apply NetAccess.encode_ext;intros i I;unfold f;rewrite firstn_all2 by (apply W;lia);reflexivity).
  rewrite Eq in T;rewrite encode_bmap. eapply charge;[eapply op_external;[reflexivity|exact T|reflexivity]|
    unfold unit_span;lia|unfold unit_work;lia].
Qed.
