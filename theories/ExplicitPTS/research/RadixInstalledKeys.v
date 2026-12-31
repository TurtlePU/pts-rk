From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixReplyTraversal RadixAdjacent RadixAdjacentPorts RadixOpenPorts.
From PTSrk.ExplicitPTS.research Require RadixRankPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Host.
Context {T:Set}(i:symbol->T)(pos:T->bool)(rules:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses (polar:forall s,pos(i s)=positive s)(incl:forall p n,rules(i p)(i n)=option_map(place i)(table p n)).
Definition value {A:Set} t:term T A:=material(lit i (base t)).
Definition counter {A:Set} w:term T A:=material(lit i (bytes(repeat false w))).
Definition start {A:Set} w t (o:term T A):=equation(counter w)(node(i Iterate)[value t;o]).
Local Abbreviation band := (draw (fun q=>lit i (data q))(fun q=>form i (hd_form q))
 (fun v=>lit i (ret v)) (fun k=>form i (first k)) (fun k v=>form i (second k v))).
Lemma walk {A:Set} q d w val (o:term T A) : finishes visit join (Job q) d w val ->
 RAMPortTrace.path pos rules (band(Job q)o) d w (band(Returned val)o).
Proof. apply (@installed _ _ i positive pos table rules polar incl _ _ _ data hd_form ret first second visit join entered left_done joined). Qed.
Lemma enter {A:Set} (rest v o:term T A):encounter pos rules (node(i(R(RadixRankPorts.Bit false)))[rest])(node(i Iterate)[v;o])=
 Some(equation v(node(i Raise)[node(i StartDown)[rest;o]])).
Proof. cbn [encounter];rewrite !polar,incl;reflexivity. Qed.
Lemma turn {A:Set} b (v rest o:term T A):encounter pos rules (node(i(Value b))[v])(node(i StartDown)[rest;o])=
 Some(equation v(node(i(Lower None))[node(i Resume)[rest;o]])).
Proof. cbn [encounter];rewrite !polar,incl;reflexivity. Qed.
Lemma resume {A:Set} b (v rest o:term T A):encounter pos rules (node(i(Value b))[v])(node(i Resume)[rest;o])=
 Some(equation rest(node(i Iterate)[v;o])).
Proof. cbn [encounter];rewrite !polar,incl;reflexivity. Qed.
Lemma stop {A:Set}(v o:term T A):encounter pos rules (node(i(R RadixRankPorts.End))[])(node(i Iterate)[v;o])=Some(equation v o).
Proof. cbn [encounter];rewrite !polar,incl;reflexivity. Qed.
Lemma digit w t {A:Set}(o:term T A):exists d,RAMPortTrace.path pos rules (start (S w) t o) d
 (digit_cost(RadixPartition.leaves t)) (start w (RadixAdjacent.pass t) o) /\ d<=6*RadixPartition.height t+6.
Proof.
 destruct (up_run t)as [u [U Du]];pose proof(walk (node(i StartDown)[counter w;o]) U)as Top.
 destruct(RadixAdjacent.up t)as [b work]eqn:E;unfold value_up in Top;rewrite E in Top.
 destruct (down_run work None)as [v [V Dv]];pose proof(walk (node(i Resume)[counter w;o]) V)as Bot.
 pose proof(shape t)as Sh;rewrite E in Sh;cbn [snd] in Sh;destruct Sh as [K H];rewrite K in Bot;rewrite H in Dv.
 exists (1+(u+(1+(v+1))));split;[|lia]. unfold digit_cost;
 replace (5*RadixPartition.leaves t-3+(4*RadixPartition.leaves t-3)+3)
   with (1+((5*RadixPartition.leaves t-3)+(1+((4*RadixPartition.leaves t-3)+1)))) by lia.
 eapply RAMPortTrace.link;[apply RAMPortTrace.one,firing,enter|].
 eapply RAMPortTrace.link;[exact Top|]. eapply RAMPortTrace.link;[apply RAMPortTrace.one,firing,turn|].
 eapply RAMPortTrace.link;[exact Bot|];apply RAMPortTrace.one,firing;unfold RadixAdjacent.pass;rewrite E;apply resume.
Qed.
Theorem run w t {A:Set}(o:term T A):exists d,
 RAMPortTrace.path pos rules (start w t o) d (w*digit_cost(RadixPartition.leaves t)+1)
   (equation(value (Nat.iter w RadixAdjacent.pass t)) o) /\ d<=1+w*(6*RadixPartition.height t+6).
Proof.
 revert t;induction w as [|w IH];intro t.
 - exists 1;split;[apply RAMPortTrace.one,firing,stop|lia].
 - destruct (digit w t o) as [d [Run D]],(IH (RadixAdjacent.pass t)) as [e [Tail E]].
   destruct (step_shape t) as [K H];rewrite K in Tail;rewrite H in E.
   exists (d+e);split;[|rewrite Nat.mul_succ_l;lia].
   rewrite Nat.iter_succ_r,Nat.mul_succ_l;replace (w*digit_cost(RadixPartition.leaves t)+digit_cost(RadixPartition.leaves t)+1)
     with (digit_cost(RadixPartition.leaves t)+(w*digit_cost(RadixPartition.leaves t)+1)) by lia.
   eapply RAMPortTrace.link;eassumption.
Qed.
End Host.
