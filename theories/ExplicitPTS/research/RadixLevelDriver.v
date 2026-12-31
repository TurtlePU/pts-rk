From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector RAMPortGraph RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixReplyTraversal RadixOpenPorts.
From PTSrk.ExplicitPTS.research Require RadixInstalledKeys RadixInstalledRank RadixAdjacentPorts RadixRankBits RadixRankPorts RadixDriveRules RadixLevelHost RadixLevelRank RadixLevelStep RadixDirectoryOrder RadixGatherPairPorts RadixGatherPairHost RadixReplyController RadixReplyValues RadixPorts RadixScatterPairPorts RadixScatterNext RadixScatterNextHost RadixScatterNextInputs.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation sym:=RadixLevelHost.symbol.
Local Abbreviation pos:=RadixLevelHost.positive.
Local Abbreviation rules:=RadixLevelHost.table.
Local Abbreviation ctl:=RadixLevelHost.Drive.
Local Abbreviation g:=RadixLevelHost.gather.
Local Abbreviation sort:=RadixLevelHost.sort.
Local Abbreviation addr:=RadixScatterNextInputs.key_field.
Local Abbreviation tail:=RadixScatterNextInputs.tag_field.
Local Abbreviation count:=RadixRankPorts.leaves.
Local Abbreviation high:=RadixRankPorts.height.
Local Abbreviation bits:=(list bool).
Record batch:Set:=Batch {home:nat; requests:list RadixGatherPairPorts.requests; queries:rope(bits*bits)}.
Section Levels.
Variables aw f:nat.
Definition good b :=
 let h:=home b in let rs:=requests b in let qs:=queries b in
 0<length rs<=2^h /\ length rs<=2^f /\
 Forall (fun r:RadixGatherPairPorts.requests=>length(snd r)=aw) rs /\
 Forall (fun q:bits*bits=>length(fst q)=aw) (seq_of qs) /\
 seq_of(RadixScatterNextInputs.raw_asks qs)=RadixGatherPairPorts.requested rs /\
 map snd(seq_of qs)=map (digits(S h))(seq 0 (leaves qs)).
Definition packet_bank t b:=RadixScatterNextInputs.raw t (queries b).
Definition mathematical t b:=RadixLevelStep.names f
 (RadixLevelStep.items aw f(addr aw)(tail aw)(seq_of(packet_bank t b))(requests b)).

Definition commands {A:Set}:term sym A:=RadixGatherPairHost.obj g
 (RadixReplyController.commands(RadixReplyValues.phases aw f)).
Definition field_head {A:Set} h:term sym A:=node(ctl RadixDriveRules.Head)[rename sort(RadixPorts.counter(S aw));
 commands;rename sort(RadixPorts.counter(S h))].
Definition field_tail {A:Set} h d:term sym A:=node(ctl RadixDriveRules.Fields)[field_head h;
 RadixGatherPairHost.copied g (RadixScatterPairPorts.directory d);rename sort(RadixPorts.counter(2*f));
 RadixInstalledKeys.counter RadixLevelHost.Adj (2*f);RadixInstalledRank.counter RadixLevelRank.rank f].
Definition instruction {A:Set} b (rest:term sym A):=
 let dir:=RadixScatterPairPorts.indexed (home b) (map snd(requests b)) in
 node(ctl RadixDriveRules.More)[rename RadixLevelHost.next(material(RadixScatterNext.asks(queries b)));
  match dir with Some d=>field_tail(home b)d |None=>node(ctl RadixDriveRules.Empty)[] end;rest].
Fixpoint program {A:Set}(bs:list batch):term sym A:=match bs with
 |[]=>node(ctl RadixDriveRules.Stop)[]|b::tl=>instruction b (program tl) end.
Definition rank_root {A:Set} t:term sym A:=RadixInstalledRank.value RadixLevelRank.rank t.
Definition loop {A:Set} prog stack (o:term sym A):=node(ctl RadixDriveRules.Loop)[prog;stack;o].
Definition start {A:Set} t bs acc(o:term sym A):=equation(rank_root t)(loop(program bs)acc o).
Definition exit_ {A:Set} t acc(o:term sym A):=equation(node(ctl RadixDriveRules.Complete)[rank_root t;acc])o.
Definition keep {A:Set} t (acc:term sym A):=node(ctl RadixDriveRules.Keep)
 [rename sort(RadixPorts.tree(RadixScatterNext.archives t));acc].
Lemma select {A:Set} t prog acc(o:term sym A):
 RAMPortTrace.path pos rules (equation(rank_root t)(loop prog acc o)) 1 1
 (equation prog(node(ctl RadixDriveRules.Select)[rank_root t;acc;o])).
Proof. destruct t;apply RAMPortTrace.one,firing;reflexivity. Qed.
Lemma stopping {A:Set} t acc(o:term sym A):RAMPortTrace.path pos rules(start t [] acc o)2 2(exit_ t acc o).
Proof. change 2 with (1+1);eapply RAMPortTrace.link;[apply select|apply RAMPortTrace.one,firing;reflexivity]. Qed.
Lemma ready {A:Set} b rest acc t d (o:term sym A):
 RadixScatterPairPorts.indexed(home b)(map snd(requests b))=Some d ->
 RAMPortTrace.path pos rules (equation(instruction b rest)(node(ctl RadixDriveRules.Select)[rank_root t;acc;o])) 1 1
 (RadixScatterNextHost.collect_input t (queries b) (node(ctl RadixDriveRules.Save)[field_tail(home b)d;rest;acc;o])).
Proof. intro E;unfold instruction;rewrite E;unfold RadixScatterNextHost.collect_input,rank_root,RadixInstalledRank.value.
rewrite !lit_term;apply RAMPortTrace.one,firing;reflexivity. Qed.
Lemma attach {A:Set} t b rest acc d(o:term sym A):
 RadixScatterNext.address_width t aw->Forall(fun q:bits*bits=>length(fst q)=aw)(seq_of(queries b))->
 RadixScatterPairPorts.indexed(home b)(map snd(requests b))=Some d ->
 RAMPortTrace.path pos rules
 (RadixScatterNextHost.returned_bank(Fork(RadixScatterNext.writes t)(RadixScatterNext.queries(queries b)))
  (RadixScatterNext.archives t)(node(ctl RadixDriveRules.Save)[field_tail(home b)d;rest;acc;o]))
 3 3 (RadixLevelStep.address_start aw aw f (home b)(addr aw)(tail aw)(tail aw)(packet_bank t b)(requests b)
   (loop rest (keep t acc) o)).
Proof.
 intros Addr Q Dir;unfold RadixLevelStep.address_start,RadixGatherPairHost.start,RadixGatherPairHost.saved,packet_bank.
 rewrite Dir,RadixScatterNextInputs.private_bank by assumption.
 change 3 with (1+(1+1)).
 eapply RAMPortTrace.link;[apply RAMPortTrace.one,firing;reflexivity|].
 eapply RAMPortTrace.link;[apply RAMPortTrace.one,firing;reflexivity|apply RAMPortTrace.one,firing;reflexivity].
Qed.
Definition stage_rounds t b :=
 let qs:=queries b in 5+(3*Nat.max(high t)(height qs)+2*f+2*aw+8)+
 RadixLevelStep.rounds aw aw f (home b) (height(packet_bank t b)).
Definition stage_work t b:=
 5+((2*f+2*aw+8)*count t+(2*aw+6)*leaves(queries b))+
 RadixLevelStep.work aw aw f (home b) (leaves(packet_bank t b)) (length(requests b)).
Lemma shape_raw t q:height(RadixScatterNextInputs.raw t q)=S(Nat.max(high t)(height q)) /\
 leaves(RadixScatterNextInputs.raw t q)=count t+leaves q.
Proof.
 assert(W:height(RadixScatterNextInputs.raw_writes t)=high t /\ leaves(RadixScatterNextInputs.raw_writes t)=count t).
 { induction t as [b bs x|c v a l [L K] r [R J]];cbn;[split;reflexivity|now rewrite L,R,K,J]. }
 assert(Q:leaves(RadixScatterNextInputs.raw_asks q)=leaves q /\ height(RadixScatterNextInputs.raw_asks q)=height q)by apply RadixSortedRead.mapped_shape.
 cbn [RadixScatterNextInputs.raw height leaves];destruct W as [H K],Q as [C D];split;f_equal;[f_equal| |];assumption.
Qed.
Theorem one_level {A:Set} t b bs acc(o:term sym A):
 good b -> RadixScatterNext.address_width t aw->RadixRankBits.width t f->
 exists u d v,RAMPortTrace.path pos rules(start t (b::bs) acc o)d v(start u bs (keep t acc)o) /\
 RadixRankBits.result u=mathematical t b /\ RadixScatterNext.address_width u aw /\ RadixRankBits.width u f /\
 count u=length(requests b) /\ high u<=home b+2*f /\ d<=stage_rounds t b /\ v<=stage_work t b.
Proof.
 intros [Cap [Fits [Sites [Qs [Req Homes]]]]] Addr Width.
 set(rs:=requests b);set(q:=queries b);set(h:=home b);fold rs q h in Cap,Fits,Sites,Qs,Req,Homes.
 pose proof (@RadixDirectoryOrder.indexed_order _ h (map snd rs) ltac:(rewrite length_map;exact(proj2 Cap)))as [Sdir _].
 destruct(RadixScatterPairPorts.indexed h (map snd rs))as [dir|]eqn:Dir;[|].
 2: { cbn [opt_contents] in Sdir;apply (f_equal (@length bits)) in Sdir;rewrite length_map in Sdir;change (0=length rs) in Sdir;exfalso;eapply (Nat.lt_irrefl 0);rewrite Sdir at 2;exact(proj1 Cap). }
 set (save:=node(ctl RadixDriveRules.Save)[field_tail h dir;program bs;acc;o]).
 destruct (@RadixScatterNextHost.collect_into A aw f t q save Addr Width Qs) as [d [v [Go [D V]]]].
 set(raw:=packet_bank t b);set(out:=loop(program bs)(keep t acc)o).
 pose proof(@RadixScatterNextInputs.raw_sizes aw f t q Addr Width Qs)as Sizes.
 assert(Requested:filter RadixLookup.ask(seq_of raw)=RadixGatherPairPorts.requested rs).
 { unfold raw,packet_bank,RadixScatterNextInputs.raw;cbn [seq_of];rewrite filter_app,RadixScatterNextInputs.filter_writes,RadixScatterNextInputs.filter_asks;exact Req. }
 pose proof(@RadixScatterNextInputs.raw_home aw q t Qs)as Home.
 assert(HomeId:map(tail aw)(filter RadixLookup.ask(seq_of raw))=map(digits(S h))(seq 0(length(filter RadixLookup.ask(seq_of raw))))).
 { etransitivity;[exact Home|];etransitivity;[exact Homes|];f_equal;f_equal;rewrite Requested,<-Req.
   unfold RadixScatterNextInputs.raw_asks;rewrite RadixSortedRead.mapped_contents,length_map,seq_length;reflexivity. }
 destruct (@RadixLevelStep.rank_requests A aw aw f h (addr aw)(tail aw)(tail aw) raw rs out Sizes Cap Fits Requested HomeId)
 as [u [e [z [Rank [Result [W [K [Ht [Depth Work]]]]]]]]].
 exists u,(1+(1+(d+(3+e)))),(1+(1+(v+(3+z))));split.
 - eapply RAMPortTrace.link;[apply select|]. eapply RAMPortTrace.link;[eapply ready;exact Dir|].
   eapply RAMPortTrace.link;[exact Go|]. eapply RAMPortTrace.link;[apply attach;assumption|exact Rank].
 - split;[exact Result|];split;[apply RadixLevelStep.payload_width;rewrite Result;apply RadixLevelStep.site_width;exact Sites|].
   split;[exact W|];split;[exact K|];split;[exact Ht|];split.
   + replace (1+(1+(d+(3+e)))) with ((5+d)+e) by lia;apply Nat.add_le_mono;[apply Nat.add_le_mono_l;exact D|exact Depth].
   + replace (1+(1+(v+(3+z)))) with ((5+v)+z) by lia;apply Nat.add_le_mono;[apply Nat.add_le_mono_l;exact V|exact Work].
Qed.
End Levels.
Print Assumptions one_level.
