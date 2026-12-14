From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetCompare NetControl NetPropagate.
From PTSrk.ExplicitPTS Require Routing SortingNetwork BatchMemory.
From Equations Require Import Equations.
Import ListNotations.

Lemma stream_size bs : copyable (stream bs) /\ agents (stream bs)=S(length bs).
Proof. induction bs;cbn;intuition auto using copyable. Qed.
Lemma height_size t : copyable t -> height t<=agents t.
Proof. induction 1;cbn;lia. Qed.
Lemma keep_after_erase t out : copyable t -> exists d v,
  trace (Wait (Keep out) (Job (Local Erase) t [])) d v [out] /\
  d<=3*agents t+1 /\ v<=3*agents t+1.
Proof.
  intros Ok. destruct (joined_erase _ Ok) as [d [v [T [D V]]]];pose proof (height_size _ Ok).
  eexists; eexists;split;[eapply wait_trace;[exact T|reflexivity|constructor]|lia].
Qed.

Definition response home (flag:bool) value := Leaf (Cell home (if flag then Leaf value else Nil)).
Lemma equal_tail bs : forall same home value, copyable value ->
  exists d v, trace (Job (EqTail same) (stream bs) [home;value]) d v
    [response home (same && (number bs=?0)) value] /\
    d<=length bs+3*agents value+2 /\ v<=length bs+3*agents value+2.
Proof.
  induction bs as [|b bs IH];intros same home value Ok.
  - destruct same.
    + exists 1,1;split;[eapply job;[reflexivity|constructor]|cbn;lia].
    + destruct (keep_after_erase _ (Leaf (Cell home Nil)) Ok) as [d [v [T [D V]]]].
      exists (S d),(S v);split;[eapply job;[reflexivity|exact T]|cbn;lia].
  - destruct (IH (same && negb b) home value Ok) as [d [v [T [D V]]]].
    exists (S d),(S v);split;[|cbn [length];lia]. eapply job;[reflexivity|].
    replace (same && (number (b::bs)=?0)) with ((same && negb b) && (number bs=?0));[exact T|].
    destruct same,b;cbn [number Nat.b2n andb negb];repeat match goal with
    |- context [Nat.eqb ?x ?y] => destruct (Nat.eqb_spec x y) end;try reflexivity;lia.
Qed.
Lemma equal_key a : forall b same home value, copyable value ->
  exists d v, trace (Job (EqLeft same) (stream a) [stream b;home;value]) d v
    [response home (same && (number a=?number b)) value] /\
    d<=2*length a+length b+3*agents value+3 /\ v<=2*length a+length b+3*agents value+3.
Proof.
  induction a as [|x a IH];intros b same home value Ok.
  - destruct (equal_tail b same home value Ok) as [d [v [T [D V]]]].
    exists (S d),(S v);split;[cbn [number];rewrite Nat.eqb_sym;eapply job;[reflexivity|exact T]|cbn;lia].
  - destruct b as [|y b].
    + destruct (IH [] (same&&negb x) home value Ok) as [d [v [T [D V]]]].
      exists (S(S d)),(S(S v));split;[|cbn [length] in *;lia].
      do 2 (eapply job;[reflexivity|]).
      replace (same && (number (x::a)=?number [])) with ((same&&negb x)&&(number a=?number []));[exact T|].
      destruct x,same;cbn [number Nat.b2n andb negb];repeat match goal with
      |- context [Nat.eqb ?x ?y] => destruct (Nat.eqb_spec x y) end;try reflexivity;lia.
    + destruct (IH b (same&&Bool.eqb y x) home value Ok) as [d [v [T [D V]]]].
      exists (S(S d)),(S(S v));split;[|cbn [length] in *;lia].
      do 2 (eapply job;[reflexivity|]).
      replace (same&&(number (x::a)=?number (y::b))) with ((same&&Bool.eqb y x)&&(number a=?number b));[exact T|].
      destruct x,y,same;cbn [number Nat.b2n andb Bool.eqb];repeat match goal with
      |- context [Nat.eqb ?x ?y] => destruct (Nat.eqb_spec x y) end;try reflexivity;lia.
Qed.

Section Packets.
Context {A:Type} (request:A->bool) (address home value:A->list bool).
Definition keybits a := request a :: address a.
Definition data a := Cell (stream (home a)) (if request a then Nil else stream (value a)).
Definition entry := item keybits data.
Definition marker (a:A) := if request a then None else Some a.
Definition stored (a:A) := Cell (stream (address a)) (stream (value a)).
Definition answer (a:A) (m:option A) :=
  if request a then match m with
    | None=>None | Some b => if number (address a)=?number (address b) then Some (value b) else None end
  else Some (value a).
Definition answers (p:A*option A) := optional stream (answer (fst p) (snd p)).
Definition row (p:A*option A) := operand (home (fst p)) (answers p).
Variable w:nat.
Hypothesis limits : forall a, length(address a)<=w /\ length(home a)<=w /\ length(value a)<=w.
Definition payload_bound := 2*w+5.
Definition lane_cost := 15*w+40.

Lemma marker_bound : fits stored payload_bound.
Proof.
  intros [a|]; [|cbn;unfold payload_bound; intuition auto using copyable;lia].
  destruct (limits a) as [La [Lh Lv]]. destruct (stream_size (address a)) as [Ca Aa],
    (stream_size (value a)) as [Cv Av].
  assert (C:copyable (optional stored (Some a))) by (cbn;repeat constructor;assumption).
  pose proof (height_size _ C);split;[exact C|].
  cbn [optional stored agents];cbn [optional stored agents] in H;unfold payload_bound;lia.
Qed.
Lemma mark_lane a : exists d v, trace (Job Mark (Leaf (entry a)) []) d v
  [Leaf (optional stored (marker a))] /\ d<=lane_cost /\ v<=lane_cost.
Proof.
  destruct (limits a) as [La [Lh Lv]]. destruct (stream_size (address a)) as [Ca Aa],
    (stream_size (home a)) as [Ch Ah],(stream_size (value a)) as [Cv Av].
  unfold marker,entry,item,keybits,operand,data. destruct (request a).
  - assert (C:copyable (Cell (stream (address a)) (Cell (stream (home a)) Nil))) by (repeat constructor;assumption).
    destruct (keep_after_erase _ (Leaf Nil) C) as [d [v [T [D V]]]].
    eexists;eexists;split;[do 3 (eapply job;[reflexivity|]);exact T|].
    cbn [agents] in *;unfold lane_cost;lia.
  - destruct (keep_after_erase _ (Leaf (Leaf (stored a))) Ch) as [d [v [T [D V]]]].
    eexists;eexists;split;[do 4 (eapply job;[reflexivity|]);exact T|unfold lane_cost;lia].
Qed.
Lemma reply_lane a c : exists d v,
  trace (Job ReplyMap (Leaf (entry a)) [Leaf (optional stored c)]) d v [Leaf (row (a,c))] /\
  d<=lane_cost /\ v<=lane_cost.
Proof.
  destruct (limits a) as [La [Lh Lv]]. destruct (stream_size (address a)) as [Ca Aa].
  destruct (marker_bound c) as [Cc [_ Ac]]. unfold entry,item,keybits,data,row,answers,operand,answer.
  cbn [fst snd]. destruct (request a).
  - destruct c as [b|].
    + destruct (limits b) as [Lb [_ Vb]], (stream_size (value b)) as [Cb Ab].
      destruct (equal_key (address a) (address b) true (stream (home a)) (stream (value b)) Cb)
        as [d [v [T [D V]]]]. eexists;eexists;split.
      * do 8 (eapply job;[reflexivity|]); unfold response in T;cbn [andb] in T;
          destruct (number (address a)=?number (address b));exact T.
      * unfold lane_cost;lia.
    + destruct (keep_after_erase _ (Leaf (Cell (stream (home a)) Nil)) Ca) as [d [v [T [D V]]]].
      eexists;eexists;split;[do 7 (eapply job;[reflexivity|]);exact T|unfold lane_cost;lia].
  - assert (Ok:copyable (Cell (stream (address a)) (optional stored c))) by (now constructor).
    destruct (keep_after_erase _ (Leaf (Cell (stream (home a)) (Leaf (stream (value a))))) Ok)
      as [d [v [T [D V]]]].
    eexists;eexists;split;[do 5 (eapply job;[reflexivity|]);exact T|].
    cbn [agents] in *;unfold lane_cost,payload_bound in *;lia.
Qed.

Lemma mark_bank h (t:Routing.bank A h) : exists d v,
  trace (Job Mark (encode entry t) []) d v [encode (optional stored) (bmap marker t)] /\
  d<=3*h+lane_cost /\ v+3<=(lane_cost+3)*2^h.
Proof.
  induction t.
  - destruct (mark_lane a) as [d [v [T [D V]]]];exists d,v;split;[exact T|cbn [Nat.pow];lia].
  - destruct IHt1 as [d [v [X [D V]]]], IHt2 as [e [u [Y [E U]]]].
    destruct (join_trace Fork1 _ _ _ _ X _ _ _ _ _ Y eq_refl) as [dj [J B]].
    eexists;eexists;split;[eapply job;[reflexivity|exact J]|rewrite Nat.pow_succ_r';split;[lia|nia]].
Qed.
Lemma reply_bank h (t:Routing.bank A h) : forall (u:Routing.bank (option A) h),exists d v,
  trace (Job ReplyMap (encode entry t) [encode (optional stored) u]) d v [encode row (Routing.zip t u)] /\
  d<=4*h+lane_cost /\ v+4<=(lane_cost+4)*2^h.
Proof.
  induction t as [x|h l L r R];intros u.
  - dependent elimination u as [Routing.lane b].
    destruct (reply_lane x b) as [d [v [T [D V]]]];exists d,v;split;[exact T|cbn [Nat.pow];lia].
  - dependent elimination u as [Routing.fork a b];rename h0 into h.
    destruct (L a) as [d [v [X [D V]]]], (R b) as [e [u [Y [E U]]]].
    destruct (join_trace Fork1 _ _ _ _ X _ _ _ _ _ Y eq_refl) as [dj [J B]].
    eexists;eexists;split;[do 2(eapply job;[reflexivity|]);exact J|rewrite Nat.pow_succ_r';split;[lia|nia]].
Qed.
Definition entry_bound := 3*w+8.
Lemma bank_nodes h (t:Routing.bank A h) :
  copyable (encode entry t) /\ height (encode entry t)<=h+entry_bound /\
  agents (encode entry t)+1<=entry_bound*2^h.
Proof.
  induction t as [a|h l [Cl [Dl Vl]] r [Cr [Dr Vr]]].
  - destruct (limits a) as [La [Lh Lv]]. destruct (stream_size (address a)) as [Ca Aa],
      (stream_size (home a)) as [Ch Ah],(stream_size (value a)) as [Cv Av].
    assert (C:copyable (encode entry (Routing.lane a))).
    { cbn [encode];unfold entry,item,keybits,operand,data;cbn [stream];destruct (request a);repeat constructor;assumption. }
    split;[exact C|]. pose proof (height_size _ C). unfold entry,item,keybits,operand,data,entry_bound in *.
    cbn [encode stream agents Nat.pow] in *. destruct (request a);cbn [agents] in *;lia.
  - cbn [encode];split;[now constructor|]. cbn [agents height];rewrite Nat.pow_succ_r';split;[lia|nia].
Qed.

Definition ordered_bank {h} (t:Routing.bank A h) := SortingNetwork.sort h (key_value keybits) true t.
Definition carriers {h} (t:Routing.bank A h) := fst (scan (bmap marker (ordered_bank t))).
Definition reply_bank_values {h} (t:Routing.bank A h) := Routing.zip (ordered_bank t) (carriers t).
Definition gather {h} (t:Routing.bank A h) :=
  SortingNetwork.sort h (fun p=>number (home (fst p))) true (reply_bank_values t).
Definition span_bound h := sort_span (S w) h +3*(h+entry_bound)+3*h+lane_cost+
  depth payload_bound h+3*payload_bound+4*h+lane_cost+sort_span w h+12.
Definition work_bound h := sort_work (S w) h+
  (3*entry_bound+(lane_cost+3)+(lane_cost+4))*2^h+
  work payload_bound h+3*payload_bound+sort_work w h+12.

(** One controller issues both sorts, marks the sorted requests, performs
    multicast propagation, checks the returned address, erases the unused
    summary and returns replies in home order. *)
Theorem gather_trace h (t:Routing.bank A h) : exists d v,
  trace (Job Gather (encode entry t) []) d v [encode row (gather t)] /\
    d<=span_bound h /\ v<=work_bound h.
Proof.
  destruct (sort_trace keybits data (S w) ltac:(intro a;unfold keybits;cbn;pose proof(limits a);lia)
    h true t) as [ds [vs [S1 [Ds Vs]]]].
  set (s:=ordered_bank t). change (trace (Job (Sort true) (encode entry t) []) ds vs [encode entry s]) in S1.
  destruct (bank_nodes h s) as [C [HC AC]]. destruct (joined_copy _ C) as [dc [vc [C0 [Dc Vc]]]].
  destruct (mark_bank h s) as [dm [vm [M [Dm Vm]]]].
  destruct (propagation_trace stored payload_bound marker_bound _ (bmap marker s))
    as [dp [vp [P [Dp Vp]]]].
  set (b:=bmap marker s). set (last:=snd (scan b)).
  destruct (marker_bound last) as [Cl [Hl Al]];destruct (joined_erase _ Cl) as [de [ve [E [De Ve]]]].
  destruct (reply_bank h s (fst (scan b))) as [dr [vr [R [Dr Vr]]]].
  destruct (join_trace DiscardLeft _ _ _ _ E _ _ _ _ _ R eq_refl) as [dj [J Dj]].
  destruct (sort_trace (fun p:A*option A=>home (fst p)) answers w
    ltac:(intros [a u];cbn;pose proof(limits a);lia) _ true (Routing.zip s (fst (scan b))))
    as [df [vf [F [Df Vf]]]].
  eexists;eexists;split.
  - eapply job with (s:=Wait Ordered (Job (Sort true) (encode entry t) [])). { destruct t;reflexivity. }
    eapply wait_trace;[exact S1|reflexivity|].
    eapply wait_trace;[exact C0|reflexivity|].
    eapply wait_trace;[exact M|reflexivity|].
    eapply wait_trace;[exact P|reflexivity|].
    eapply wait_trace;[exact J|reflexivity|exact F].
  - unfold span_bound,work_bound;split;[lia|rewrite !Nat.mul_add_distr_r,<-!Nat.mul_assoc;lia].
Qed.
End Packets.
