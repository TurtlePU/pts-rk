From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixOccurrenceGroups RadixVerdictWire RadixVerdictNumbers RadixVerdictRows.
From PTSrk.ExplicitPTS.research Require RadixScatterNextPacking RadixLevelGather RadixScatterNextInputs RadixPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module P:=RadixScatterNextPacking.
Local Abbreviation run:=(U.line pos table).
Definition fuel {A:Set} h:term symbol A:=word(repeat true h).
Fixpoint tree {A:Set} k(t:rope(term symbol A)):=match t with Leaf x=>x|Fork l r=>joiner k(tree k l)(tree k r)end.
Definition saved {A:Set}k(t:option(rope(term symbol A)))(o:term symbol A):=c(Right k(RadixPorts.has t))(RadixPorts.fields(option_map(tree k)t)++[o]).
Definition start {A:Set} k h xs(o:term symbol A):=equation(chain xs)(c(Take k)[fuel h;o]).
Definition stop {A:Set} k h tail t(o:term symbol A):=equation(r(Packet(RadixPorts.has t))(fuel h::chain tail::RadixPorts.fields(option_map(tree k)t)))o.
Theorem pack {A:Set} h:forall k xs(o:term symbol A),run(start k h xs o)(P.cost h xs)(stop k h(skipn(2^h)xs)(pack_rows h xs)o).
Proof. induction h as[|h IH];intros k xs o;destruct xs as[|x xs].
 - apply U.once;reflexivity.
 - do 2(eapply U.fire;[reflexivity|]);constructor.
 - rewrite skipn_nil,RadixScatterNextInputs.pack_empty,P.no_cost;apply U.once;reflexivity.
 - set(ys:=x::xs);set(left:=pack_rows h ys);set(tail:=skipn(2^h)ys);set(right:=pack_rows h tail).
   pose proof(IH k ys(c(Left k)[o]))as L;pose proof(IH k tail(saved k left o))as R.
   change(run(start k(S h)ys o)(4+P.cost h ys+P.cost h tail)(stop k(S h)(skipn(2^S h)ys)(pack_rows(S h)ys)o)).
   replace(4+P.cost h ys+P.cost h tail)with(S(S(P.cost h ys+S(P.cost h tail+1))))by lia.
   rewrite RadixScatterNextInputs.pack_split,P.pack_take;fold ys left tail right.
   replace(skipn(2^S h)ys)with(skipn(2^h)tail)by(unfold tail;rewrite skipn_skipn,Nat.pow_succ_r';f_equal;lia).
   do 2(eapply U.fire;[reflexivity|]). eapply U.join;[exact L|].
   eapply U.fire with(g:=start k h tail(saved k left o));[fold left tail;destruct left;reflexivity|].
   eapply U.join;[exact R|];apply U.once;fold right;destruct left,right,k;reflexivity. Qed.
Lemma complete {A:Set} k h xs(o:term symbol A):0<length xs<=2^h->exists t,pack_rows h xs=Some t /\ run(start k h xs o)(P.cost h xs)
 (equation(r(Packet true)[fuel h;e;tree k t])o).
Proof. intros[N H];pose proof(@pack A h k xs o)as G;rewrite skipn_all2 in G by exact H.
 pose proof(@pack_rows_contents _ h xs H)as Shape;destruct(pack_rows h xs)as[t|]eqn:E;[exists t;auto|cbn [opt_contents]in Shape;subst;cbn in N;lia]. Qed.
Fixpoint cmds {A:Set} k n (tail:term symbol A):term symbol A:=match n with 0=>tail|S m=>d k[cmds k m tail]end.
Definition clock {A:Set} n:term symbol A:=word(repeat false n).
Lemma data_plan {A:Set} rw:forall(o:term symbol A),run(equation(field rw)(c DatumPlan[o]))(2*rw+1)
 (equation(r DataPlan[field rw;cmds Datum rw(d Cend[])])o).
Proof. induction rw;intro;[apply U.once;reflexivity|];replace(2*S rw+1)with(S((2*rw+1)+1))by lia;eapply U.fire;[reflexivity|];eapply U.join;[apply IHrw|apply U.once;reflexivity]. Qed.
Lemma addr_plan {A:Set} coord:forall tail(o:term symbol A),let w:=S(RadixLevelGather.aw coord) in run(equation(field coord)(c AddrPlan[tail;o]))(2*coord+1)
 (equation(r FinalPlan[field coord;clock w;cmds Address w tail])o).
Proof. induction coord as[|j IH];intros tail o;[apply U.once;reflexivity|];replace(2*S j+1)with(S((2*j+1)+1))by lia;eapply U.fire;[reflexivity|];eapply U.join;[apply IH|].
 replace(S(RadixLevelGather.aw(S j)))with(S(S(S(RadixLevelGather.aw j))))by(unfold RadixLevelGather.aw;lia);apply U.once;reflexivity. Qed.
Lemma home_plan {A:Set} h:forall(o:term symbol A),run(equation(fuel h)(c HomePlan[o]))(2*h+1)(equation(r Word[clock h])o).
Proof. induction h;intro;[apply U.once;reflexivity|];replace(2*S h+1)with(S((2*h+1)+1))by lia;eapply U.fire;[reflexivity|];eapply U.join;[apply IHh|apply U.once;reflexivity]. Qed.
Definition verdict {A:Set} coord rw h qs lens(out:term symbol A):= let aw:=S(RadixLevelGather.aw coord)in d Check[qs;d Finish
 [clock aw;cmds Address aw(cmds Datum rw(d Cend[]));clock(S h);lens;out]].
Lemma templates {A:Set} coord rw h qs lens(out next:term symbol A):exists k,
 run(equation(field rw)(c DatumPlan[c HaveDatum[field coord;fuel(S h);qs;lens;out;next]]))k
 (equation(r Packed[field coord;field rw;verdict coord rw h qs lens out])next) /\ k<=2*(rw+coord+h)+10.
Proof. exists((2*rw+1)+S((2*coord+1)+S((2*S h+1)+1)));split;[|lia].
 eapply U.join;[apply data_plan|];eapply U.fire;[reflexivity|];eapply U.join;[apply addr_plan|];eapply U.fire;[reflexivity|];eapply U.join;[apply home_plan|apply U.once;reflexivity]. Qed.
Theorem banks {A:Set}coord rw h qs ls(out next:term symbol A):0<length ls<=2^h->0<length qs<=2^S h->
 exists lt qt k,pack_rows h ls=Some lt /\pack_rows(S h)qs=Some qt /\
 run(equation(r Rows[field coord;field rw;chain qs;chain ls])(c StartP[fuel h;out;next]))k
 (equation(r Packed[field coord;field rw;verdict coord rw h(tree Query qt)(tree Length lt)out])next) /\
 k<=6*(length ls+length qs)+2*(coord+rw)+12*h+35.
Proof. intros LC QC.
 destruct(@complete A Length h ls(c Lengths[field coord;field rw;chain qs;out;next])LC)as[lt[L Left]].
 destruct(@complete A Query(S h)qs(c Queries[tree Length lt;field coord;field rw;out;next])QC)as[qt[Q Right]].
 destruct(@templates A coord rw h(tree Query qt)(tree Length lt)out next)as[t[Run T]].
 exists lt,qt,(S(P.cost h ls+S(S(P.cost(S h)qs+S(S t)))));repeat first[assumption|split].
 - eapply U.fire;[reflexivity|];eapply U.join;[exact Left|];do 2(eapply U.fire;[reflexivity|]);eapply U.join;[exact Right|];do 2(eapply U.fire;[reflexivity|]);exact Run.
 - pose proof(P.bounded h ls);pose proof(P.bounded(S h)qs);lia. Qed.
Print Assumptions banks.
