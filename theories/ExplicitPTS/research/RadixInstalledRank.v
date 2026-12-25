From PTSrk.ExplicitPTS.research Require RadixScatterNextParallel.
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixReplyTraversal RadixRankBits RadixRankPorts RadixOpenPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Host.
Context {T:Set}(i:RadixRankPorts.symbol->T)(pos:T->bool)
 (rules:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses (polar:forall s,pos(i s)=RadixRankPorts.positive s)
 (incl:forall p n,rules(i p)(i n)=option_map(place i)(RadixRankPorts.table p n)).
Definition value {A:Set} t:term T A:=material(lit i (RadixRankPorts.tree t)).
Definition counter {A:Set} w:term T A:=material(lit i (RadixRankPorts.bits(repeat false w))).
Definition start {A:Set} w t (o:term T A):=equation(counter w)(node(i Loop)[value t;o]).
Lemma sweep m t {A:Set}(o:term T A):exists d,
 RadixScatterNextParallel.trail pos rules (equation(value t)(node(i(Run m))[o])) d (4*leaves t-3)
  (equation(node(i(Value(fst(sweep_value m t))))[value(snd(sweep_value m t))])o) /\ d<=3*height t+1.
Proof.
 destruct (cost_of_sweep t m) as [d [Run Span]];exists d;split;[|assumption].
 exact (@protected_run _ _ i RadixRankPorts.positive pos RadixRankPorts.table rules polar incl _ _ _
   request handle returned first second visit answer entered left_done joined A (Job(m,t)) d _ _ o Run).
Qed.
Lemma enter {A:Set} (rest v o:term T A):encounter pos rules (node(i(Bit false))[rest])(node(i Loop)[v;o])=
 Some(equation v(node(i(Run Sum))[node(i StartDown)[rest;o]])).
Proof. cbn [encounter];rewrite !polar,incl;reflexivity. Qed.
Lemma turn {A:Set} b (v rest o:term T A):encounter pos rules (node(i(Value b))[v])(node(i StartDown)[rest;o])=
 Some(equation v(node(i(Run(Prefix false)))[node(i Resume)[rest;o]])).
Proof. cbn [encounter];rewrite !polar,incl;reflexivity. Qed.
Lemma resume {A:Set} b (v rest o:term T A):encounter pos rules (node(i(Value b))[v])(node(i Resume)[rest;o])=
 Some(equation rest(node(i Loop)[v;o])).
Proof. cbn [encounter];rewrite !polar,incl;reflexivity. Qed.
Lemma stop {A:Set}(v o:term T A):encounter pos rules (node(i End)[])(node(i Loop)[v;o])=Some(equation v o).
Proof. cbn [encounter];rewrite !polar,incl;reflexivity. Qed.
Lemma digit w t {A:Set}(o:term T A):exists d,RadixScatterNextParallel.trail pos rules (start (S w) t o) d
 (2*(4*leaves t-3)+3) (start w (pass t) o) /\ d<=6*height t+5.
Proof.
 destruct (sweep Sum t (node(i StartDown)[counter w;o])) as [u [Up U]].
 change (sweep_value Sum t) with (up t) in Up;destruct (up t) as [b work] eqn:E.
 destruct (sweep (Prefix false) work (node(i Resume)[counter w;o])) as [v [Down V]].
 pose proof (sweep_shape t false) as [K [H _]];rewrite E in K,H;cbn [snd] in K,H;rewrite K in Down;rewrite H in V.
 exists (1+(u+(1+(v+1))));split;[|lia].
 replace (2*(4*leaves t-3)+3) with (1+((4*leaves t-3)+(1+((4*leaves t-3)+1)))) by lia.
 eapply RadixScatterNextParallel.append;[apply RadixScatterNextParallel.one,RadixScatterNextParallel.firing,enter|].
 eapply RadixScatterNextParallel.append;[exact Up|]. eapply RadixScatterNextParallel.append;[apply RadixScatterNextParallel.one,RadixScatterNextParallel.firing,turn|].
 eapply RadixScatterNextParallel.append;[exact Down|];apply RadixScatterNextParallel.one,RadixScatterNextParallel.firing;unfold pass;rewrite E;apply resume.
Qed.
Theorem guarded_run w t {A:Set}(o:term T A):exists d,
 RadixScatterNextParallel.trail pos rules (start w t o) d (w*(2*(4*leaves t-3)+3)+1)
   (equation(value (Nat.iter w (@pass _) t)) o) /\ d<=1+w*(6*height t+5).
Proof.
 revert t;induction w as [|w IH];intro t.
 - exists 1;split;[apply RadixScatterNextParallel.one,RadixScatterNextParallel.firing,stop|lia].
 - destruct (digit w t o) as [d [Run D]],(IH (pass t)) as [e [Tail E]].
   destruct (sweep_shape t false) as [K [H _]],(sweep_shape (snd(up t)) false) as [_ [_ [KD HD]]].
   unfold pass in Tail,E;rewrite KD,K in Tail;rewrite HD,H in E. fold (pass t) in Tail.
   exists (d+e);split;[|rewrite Nat.mul_succ_l;lia].
   rewrite Nat.iter_succ_r,Nat.mul_succ_l;replace (w*(2*(4*leaves t-3)+3) + (2*(4*leaves t-3)+3)+1)
     with ((2*(4*leaves t-3)+3)+(w*(2*(4*leaves t-3)+3)+1)) by lia.
   eapply RadixScatterNextParallel.append;eassumption.
Qed.
Theorem run w t {A:Set}(o:term T A):exists d,
 RAMPortTrace.path pos rules (start w t o) d (w*(2*(4*leaves t-3)+3)+1)
   (equation(value (Nat.iter w (@pass _) t)) o) /\ d<=1+w*(6*height t+5).
Proof. destruct (@guarded_run w t A o) as [d[R B]].
 exists d;split;[apply RadixScatterNextParallel.actual,R|exact B]. Qed.

End Host.
Print Assumptions run.
