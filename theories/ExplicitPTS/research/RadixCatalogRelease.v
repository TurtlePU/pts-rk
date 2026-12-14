From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixReplyTraversal RadixCatalogRun RadixLevelRun.
From PTSrk.ExplicitPTS.research Require RadixLoadRules RadixDriveRules RadixLevelHost RadixLevelDriver
 RadixScatterNext RadixScatterNextHost RadixVerdictPorts RadixVerdictErase RadixVerdictBank RadixVerdictHost RadixRankPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation sym:=RadixLevelHost.symbol.
Local Abbreviation pos:=RadixLevelHost.positive.
Local Abbreviation rules:=RadixLevelHost.table.
Local Abbreviation ctl:=RadixLevelHost.Load.
Definition empty {A:Set}:term sym A:=node(RadixLevelHost.Drive RadixDriveRules.Empty)[].
Definition query_bank {A:Set} q:term sym A:=rename RadixLevelHost.next (material(RadixScatterNext.asks q)).
Definition check {A:Set} q (finish:term sym A):=node(ctl RadixLoadRules.Check)[query_bank q;finish].
Definition drain {A:Set} t q (finish:term sym A):=node(ctl RadixLoadRules.Drain)
 [RadixLevelDriver.rank_root t;query_bank q;finish].
Definition erasing {A:Set} t q(acc finish:term sym A):=equation acc(drain t q finish).
Lemma one_archive {A:Set} a f k l u t q(acc finish:term sym A):layout a f k l u->
 exists d w,RAMPortTrace.path pos rules (erasing t q(RadixLevelDriver.keep u acc)finish) d w (erasing t q acc finish) /\
 d<=3*(3*l+1)+Nat.max a f+6 /\ w<=(a+f+8)*k.
Proof.
 intros [Addr [Width [K H]]];destruct(@RadixVerdictErase.archive_width a f u Addr Width)as [Fields [Ht N]].
 set(o:=node(ctl RadixLoadRules.After)[acc;RadixLevelDriver.rank_root t;query_bank q;finish]).
 destruct (@RadixVerdictErase.tree A a f(RadixScatterNext.archives u)o Fields)as [d [w [Erase [D V]]]].
 exists(1+(d+1)),(1+(w+1));split.
 - eapply RAMPortTrace.step;[apply firing;reflexivity|]. eapply RAMPortTrace.link;[exact Erase|apply RAMPortTrace.one,firing;reflexivity].
 - change(d<=3*height(RadixScatterNext.archives u)+Nat.max a f+4)in D.
   change(w+3<=(a+f+8)*leaves(RadixScatterNext.archives u))in V;rewrite Ht in D;rewrite N in V;change(d<=3*RadixRankPorts.height u+Nat.max a f+4)in D;change(w+3<=(a+f+8)*RadixRankPorts.leaves u)in V;split.
   + eapply Nat.le_trans with(m:=3*RadixRankPorts.height u+Nat.max a f+6);[lia|].
     apply Nat.add_le_mono_r,Nat.add_le_mono_r,Nat.mul_le_mono_l,H.
   +
   eapply Nat.le_trans;[|apply Nat.mul_le_mono_l;exact K];lia.
Qed.
Lemma pop_all {A:Set} a f k l hs:Forall(layout a f k l)hs->forall t q(acc finish:term sym A),
 exists d w,RAMPortTrace.path pos rules(erasing t q(stack hs acc)finish) d w(erasing t q acc finish) /\
 d<=length hs*(3*(3*l+1)+Nat.max a f+6) /\ w<=length hs*((a+f+8)*k).
Proof.
 induction 1 as [|u us U Us IH];intros t q acc finish.
 - exists 0,0;split;[constructor|split;reflexivity].
 - destruct(IH t q(RadixLevelDriver.keep u acc)finish)as [d [w [Tail [D W]]]].
   destruct(@one_archive A a f k l u t q acc finish U)as [e [z [Pop [E Z]]]].
   exists(d+e),(w+z);split;[eapply RAMPortTrace.link;[exact Tail|exact Pop]|].
   cbn [length Nat.mul];split;lia.
Qed.
Theorem release {A:Set} a f k l hs t q(finish:term sym A):Forall(layout a f k l)hs->
 exists d w,RAMPortTrace.path pos rules (RadixLevelDriver.exit_ t(stack hs empty)(check q finish))d w
 (RadixScatterNextHost.collect_input t q finish) /\
 d<=2+length hs*(3*(3*l+1)+Nat.max a f+6) /\ w<=2+length hs*((a+f+8)*k).
Proof.
 intro Shapes;destruct(@pop_all A a f k l hs Shapes t q empty finish)as [d [w [Pop [D W]]]].
 exists(1+(d+1)),(1+(w+1));split.
 - eapply RAMPortTrace.step;[apply firing;reflexivity|];eapply RAMPortTrace.link;[exact Pop|].
   unfold RadixScatterNextHost.collect_input,erasing,drain,RadixLevelDriver.rank_root,RadixInstalledRank.value;
   rewrite RadixOpenPorts.lit_term;apply RAMPortTrace.one,firing;reflexivity.
 - split;lia.
Qed.
Print Assumptions release.
