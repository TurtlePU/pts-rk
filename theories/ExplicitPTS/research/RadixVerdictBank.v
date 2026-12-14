From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector RAMPortGraph RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixPorts RadixReplyTraversal RadixOpenPorts RadixVerdict.
From PTSrk.ExplicitPTS.research Require RadixVerdictHost RadixVerdictPorts RadixVerdictErase RadixLevelHost RadixLoadRules
 RadixLevelStep RadixGatherPairPorts RadixGatherPairHost RadixScatterNextInputs RadixScatterNextHost RadixScatterNext RadixRankPorts RadixRankBits.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation sym:=RadixLevelHost.symbol.
Local Abbreviation pos:=RadixLevelHost.positive.
Local Abbreviation rules:=RadixLevelHost.table.
Local Abbreviation sort:=RadixLevelHost.sort.
Local Abbreviation addr:=RadixScatterNextInputs.key_field.
Local Abbreviation tag:=RadixScatterNextInputs.tag_field.
Local Abbreviation raw:=RadixScatterNextInputs.raw.
Local Abbreviation Hrank:=RadixRankPorts.height.
Local Abbreviation Krank:=RadixRankPorts.leaves.
Definition finish {A:Set} aw f h lens(o:term sym A):=node(RadixLevelHost.Load RadixLoadRules.FinishBank)
 [rename sort(RadixPorts.counter(S aw));RadixGatherPairHost.obj RadixLevelHost.gather (RadixReplyController.commands(RadixReplyValues.phases aw f));
 rename sort(RadixPorts.counter(S h));RadixVerdictHost.obj(RadixVerdictPorts.bank lens);o].
Definition start {A:Set} aw f h t q lens(o:term sym A):=RadixScatterNextHost.collect_input t q(finish aw f h lens o).
Definition parked {A:Set} t(o:term sym A):=node(RadixLevelHost.Verdict RadixVerdictPorts.Park)
 [rename sort(RadixPorts.tree(RadixScatterNext.archives t));o].
Definition verdict aw f t q rs lens:=RadixVerdictHost.numeric aw f(addr aw)(tag aw)(seq_of(raw t q))rs && all lens.
Definition rounds aw f h t q (lens:rope comparison):=3*Nat.max(Hrank t)(height q)+2*f+2*aw+8+1+
 RadixVerdictHost.time aw aw f h(height(raw t q))(height lens)+(3*Hrank t+Nat.max aw f+6).
Definition work aw f h t q n (lens:rope comparison):=(2*f+2*aw+8)*Krank t+(2*aw+6)*leaves q+1+
 RadixVerdictHost.work aw aw f h(leaves(raw t q))n(leaves lens)+(aw+f+8)*Krank t.
Theorem run {A:Set} aw f h t q (rs:list RadixGatherPairPorts.requests) lens(o:term sym A):
 RadixScatterNext.address_width t aw->RadixRankBits.width t f->Forall(fun x:bytes*bytes=>length(fst x)=aw)(seq_of q)->
 0<length rs<=2^h ->seq_of(RadixScatterNextInputs.raw_asks q)=RadixGatherPairPorts.requested rs ->
 map snd(seq_of q)=map(digits(S h))(seq 0(leaves q)) ->Forall(row_width f)(seq_of lens)->
 exists d w,RAMPortTrace.path pos rules(start aw f h t q lens o)d w (RadixVerdictHost.answer(verdict aw f t q rs lens)o) /\
 d<=rounds aw f h t q lens /\ w<=work aw f h t q(length rs)lens.
Proof.
 intros Addr Width Qs Cap R Homes Lens.
 destruct(@RadixScatterNextHost.collect_into A aw f t q (finish aw f h lens o) Addr Width Qs)as [d [v [Go [D V]]]].
 pose proof(@RadixScatterNextInputs.raw_sizes aw f t q Addr Width Qs)as Sizes.
 assert(Requested:filter RadixLookup.ask(seq_of(raw t q))=RadixGatherPairPorts.requested rs).
 { unfold raw;cbn [seq_of];rewrite filter_app,RadixScatterNextInputs.filter_writes,RadixScatterNextInputs.filter_asks;exact R. }
 assert(HomeId:map(tag aw)(filter RadixLookup.ask(seq_of(raw t q)))=map(digits(S h))(seq 0(length(filter RadixLookup.ask(seq_of(raw t q)))))).
 { etransitivity;[apply RadixScatterNextInputs.raw_home,Qs|];etransitivity;[exact Homes|];f_equal;f_equal;rewrite Requested,<-R;
   unfold RadixScatterNextInputs.raw_asks;rewrite mapped_contents,length_map,seq_length;reflexivity. }
 destruct(@RadixVerdictHost.gather A aw aw f h(addr aw)(tag aw)(tag aw)(raw t q)rs lens (parked t o) Sizes Cap Requested HomeId Lens)as [e [k [Calc [E K]]]].
 fold (verdict aw f t q rs lens) in Calc.
 destruct(@RadixVerdictErase.discharge A aw f t(verdict aw f t q rs lens)o Addr Width)as [a [b [Erase [F B]]]].
 exists(d+(1+(e+a))),(v+(1+(k+b)));split;[|unfold rounds,work;split;lia].
 eapply link;[exact Go|]. eapply RAMPortTrace.step;[|eapply link;[exact Calc|exact Erase]].
 unfold RadixGatherPairHost.start;rewrite RadixScatterNextInputs.private_bank by assumption.
 apply firing;reflexivity.
Qed.
Print Assumptions run.
