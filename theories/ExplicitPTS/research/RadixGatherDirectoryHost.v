From PTSrk.ExplicitPTS.research Require RadixScatterNextParallel.
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixPorts RadixRankBits
 RadixReplyTraversal RadixOpenPorts RadixScatterNextOpen RadixGatherDirectory RadixGatherDirectoryPorts.
From PTSrk.ExplicitPTS.research Require RadixGatherDirectoryBatch RadixGatherPairHost RadixLevelDriver RadixLevelHost
 RadixLevelRank RadixInstalledRank RadixInstalledKeys RadixScatterNext RadixScatterPairPorts RadixGatherSeed RadixRankPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation sym:=RadixLevelHost.symbol.
Local Abbreviation pos:=RadixLevelHost.positive.
Local Abbreviation rules:=RadixLevelHost.table.
Local Abbreviation dir:=RadixLevelHost.directory.
Local Abbreviation cmd:=RadixLevelHost.BuildDir.
Local Abbreviation rank:=RadixLevelHost.seed_rank.
Local Abbreviation sort:=RadixLevelHost.sort.
Definition obj {A:Set} x:term sym A:=material(RadixOpenPorts.lit dir x).
Lemma enabled q:snd(advance act q)=1.
Proof. destruct q as [t V|[b bs x|c o a l r] V|s G];try reflexivity.
 change (snd(match advance_word (RadixGatherDirectory.next s)(safe_next s G) with
 |Again q=>(Job q,1)|Emit v=>(Returned v,1)|ForkJobs k l r=>(Parallel k(Job l)(Job r),1)|Blocked=>(Job(Word s G),0)end)=1).
 generalize(safe_next s G);destruct(RadixGatherDirectory.next s);reflexivity.
Qed.
Definition mark_job {A:Set} t(o:term sym A):=equation(obj(raw t))(node(cmd Mark)[o]).
Definition mark_done {A:Set} t(o:term sym A):=equation(obj(marked t))o.
Lemma marking {A:Set} t d w x(o:term sym A):finishes shape shape_join(Job t)d w x->
 RadixScatterNextParallel.trail pos rules(mark_job t o)d w(mark_done x o).
Proof. intro F;exact(@protected_active _ _ dir RadixGatherDirectoryPorts.positive pos RadixGatherDirectoryPorts.table rules
 RadixLevelHost.directory_positive RadixLevelHost.directory_hit _ _ _ raw mh marked mf ms shape shape_join
 ltac:(intros [];reflexivity) (@mentered) ltac:(intros ? [] x0;reflexivity) ltac:(intros ? [] l r;reflexivity) A _ _ _ _ o F). Qed.
Definition zip_job {A:Set} q(o:term sym A):=equation(obj(look q))(agent(RadixOpenPorts.form dir(op q))[o]).
Definition zip_done {A:Set} v(o:term sym A):=equation(obj(obtained v))o.
Lemma zipping {A:Set} q d w b(o:term sym A):finishes act dir_join(Job q)d w b->
 RadixScatterNextParallel.trail pos rules(zip_job q o)d w(zip_done b o).
Proof. intro F;exact(@protected_active _ _ dir RadixGatherDirectoryPorts.positive pos RadixGatherDirectoryPorts.table rules
 RadixLevelHost.directory_positive RadixLevelHost.directory_hit _ _ _ look op obtained df ds act dir_join enabled
 (@entered) ltac:(intros ? [] [a b0];reflexivity) ltac:(intros ? [] [l a] [r b0];reflexivity) A _ _ _ _ o F). Qed.

Lemma word_rank {A:Set} bs:@obj A(word bs)=material (RadixOpenPorts.lit rank(RadixRankPorts.bits bs)).
Proof. induction bs;unfold obj in *;cbn [word RadixRankPorts.bits RadixOpenPorts.lit material map];cbn [dir];congruence. Qed.
Lemma rank_layout {A:Set} t:obj(rankbank t)=@RadixInstalledRank.value sym rank A t.
Proof. pose proof (@word_rank A)as E;unfold obj in E;induction t;unfold obj,RadixInstalledRank.value in *;
 cbn [rankbank RadixRankPorts.tree RadixOpenPorts.lit material map];rewrite ?E,?IHt1,?IHt2;reflexivity. Qed.
Lemma word_sort {A:Set} bs:@obj A(word bs)=rename sort(RadixPorts.bits bs).
Proof. induction bs;unfold obj in *;cbn [word RadixPorts.bits RadixOpenPorts.lit material rename map];cbn [dir sort];rewrite ?IHbs;reflexivity. Qed.
Lemma source_layout {A:Set} t:@obj A(raw t)=rename sort(RadixPorts.tree(source_graph t)).
Proof. pose proof (@word_sort A)as E;unfold obj in E;induction t as [x|l L r R];unfold obj,source_graph in *;
 cbn [raw rmap source RadixPorts.tree RadixPorts.fork_term RadixOpenPorts.lit material rename map];rewrite ?E,?L,?R;reflexivity. Qed.
Lemma ask_rank {A:Set} bs:@obj A(word bs)=rename RadixLevelHost.next(material(RadixScatterNext.rank_word bs)).
Proof. induction bs;unfold obj in *;cbn [word RadixScatterNext.rank_word RadixOpenPorts.lit material rename map];cbn [dir RadixLevelHost.next];rewrite ?IHbs;reflexivity. Qed.
Lemma ask_sort {A:Set} bs:@obj A(word bs)=rename RadixLevelHost.next(material(RadixScatterNext.sort_word bs)).
Proof. induction bs;unfold obj in *;cbn [word RadixScatterNext.sort_word RadixOpenPorts.lit material rename map];cbn [dir RadixLevelHost.next sort];rewrite ?IHbs;reflexivity. Qed.
Lemma asks_layout {A:Set} t:@obj A(asks t)=rename RadixLevelHost.next(material(RadixScatterNext.asks t)).
Proof. pose proof (@ask_rank A)as E;pose proof (@ask_sort A)as S;unfold obj in E,S;
 induction t as [[a h]|l L r R];unfold obj in *;cbn [asks RadixScatterNext.asks RadixOpenPorts.lit material rename map];try (rewrite (E a),(S h));rewrite ?L,?R;reflexivity. Qed.
Lemma site_word {A:Set} bs:@obj A(word bs)=RadixGatherPairHost.copied RadixLevelHost.gather(RadixScatterPairPorts.word bs).
Proof. induction bs;unfold obj,RadixGatherPairHost.copied in *;cbn [word RadixScatterPairPorts.word RadixOpenPorts.lit material map];
 cbn [dir RadixGatherPairHost.into_pair RadixLevelHost.gather sort];rewrite ?IHbs;reflexivity. Qed.
Lemma sites_layout {A:Set} t:@obj A(sites t)=RadixGatherPairHost.copied RadixLevelHost.gather(RadixScatterPairPorts.directory t).
Proof. pose proof (@site_word A)as E;unfold obj,RadixGatherPairHost.copied in E;induction t as [a|l L r R];unfold obj,RadixGatherPairHost.copied in *;
 cbn [sites RadixScatterPairPorts.directory RadixOpenPorts.lit material map];rewrite ?E,?L,?R;reflexivity. Qed.
Definition template {A:Set} aw f h:term sym A:=node(cmd Template)[RadixLevelDriver.field_head aw f h;
 rename sort(RadixPorts.counter(2*f));RadixInstalledKeys.counter RadixLevelHost.Adj(2*f);
 RadixInstalledRank.counter rank f].
Definition finish {A:Set} aw f h(rest o:term sym A):=node(cmd Finish)[template aw f h;rest;o].
Definition start {A:Set} aw f h t(rest o:term sym A):=equation(rename sort(RadixPorts.tree(source_graph t)))
 (node(cmd Mark)[node(cmd Number)[RadixInstalledRank.counter rank h;finish aw f h rest o]]).
Definition assembled {A:Set} aw f h b(rest:term sym A):=node(RadixLevelHost.Drive RadixDriveRules.More)
 [obj(asks(fst b));node(RadixLevelHost.Drive RadixDriveRules.Fields)[RadixLevelDriver.field_head aw f h;obj(sites(snd b));
 rename sort(RadixPorts.counter(2*f));RadixInstalledKeys.counter RadixLevelHost.Adj(2*f);RadixInstalledRank.counter rank f];rest].
Lemma stitch {A:Set} aw f h b(rest o:term sym A):
 RadixScatterNextParallel.trail pos rules(zip_done b(finish aw f h rest o)) 2 2(equation(assembled aw f h b rest)o).
Proof. destruct b as [qs ss];change 2 with (1+1);eapply RadixScatterNextParallel.step_closed with(h:=equation(template aw f h)(node(cmd Stitch)[obj(asks qs);obj(sites ss);rest;o]));
 [apply RadixScatterNextParallel.firing;reflexivity|apply RadixScatterNextParallel.one,RadixScatterNextParallel.firing;reflexivity]. Qed.
Lemma original_shape t:RadixRankPorts.height t=RadixPartition.height(original t) /\ RadixRankPorts.leaves t=RadixPartition.leaves(original t).
Proof. induction t as [|c o a l [L N] r [R M]];[split;reflexivity|cbn [original RadixRankPorts.height RadixRankPorts.leaves RadixPartition.height RadixPartition.leaves];rewrite L,N,R,M;auto]. Qed.
Lemma tagged_shape t:RadixRankPorts.height(tagged t)=RadixPartition.height t /\ RadixRankPorts.leaves(tagged t)=RadixPartition.leaves t.
Proof. induction t as [|l [L N] r [R M]];[split;reflexivity|];unfold tagged,blank,RadixGatherSeed.units in *;cbn [rmap seed RadixRankPorts.height RadixRankPorts.leaves RadixPartition.height RadixPartition.leaves] in *;rewrite L,N,R,M;auto. Qed.

Theorem construct {A:Set} aw f h t(rest o:term sym A):
 Forall(fixed aw)(seq_of t)->
 let H:=RadixPartition.height t in let K:=RadixPartition.leaves t in
 exists d w,RadixScatterNextParallel.trail pos rules(start aw f h t rest o)d w
 (equation(assembled aw f h(built(addresses h t))rest)o) /\
 d<=3*H+1+1+(1+h*(6*H+5))+(4*H+h+4*aw+7)+2 /\
 w<=4*K+1+(1+h*(8*K+3))+(h+4*aw+11)*K+2.
Proof.
 intros Width H K;set(u:=addresses h t). destruct(numbered_shape h t)as [O E];fold u in O,E.
 assert (W:Forall(fixed aw)(seq_of(original u)))by(rewrite O;exact Width).
 assert (V:valid u). { unfold valid;rewrite O;revert Width;apply Forall_impl;intros x [P [L R]];unfold sound;lia. }
 destruct(shape_exec t)as [dm [wm [Marked [DM WM]]]].
 set(out:=finish aw f h rest o);set(go:=node(cmd Zip)[obj(raw t);out]).
 destruct (@RadixInstalledRank.guarded_run sym rank pos rules (fun _=>eq_refl) RadixLevelHost.seed_rank_table h(tagged t) A go)
 as [dr [Rank DR]].
 destruct(@zip_exec u h aw V (addressed_width h t) W)as [dz [wz [Zip [DZ WZ]]]].
 set(wr:=h*(2*(4*RadixRankPorts.leaves(tagged t)-3)+3)+1).
 exists(dm+(1+(dr+(dz+2)))),(wm+(1+(wr+(wz+2))));split.
 - unfold start;rewrite <-source_layout. eapply RadixScatterNextParallel.append;[apply marking,Marked|].
   eapply RadixScatterNextParallel.step_closed with(h:=RadixInstalledRank.start rank h(tagged t)go).
   + unfold mark_done;change (RadixScatterNextParallel.closed_round pos rules(equation(node(cmd RadixGatherDirectoryPorts.Marked)[obj(raw t);obj(rankbank(tagged t))])
     (node(cmd Number)[RadixInstalledRank.counter rank h;out]))1(RadixInstalledRank.start rank h(tagged t)go)).
     rewrite rank_layout;apply RadixScatterNextParallel.firing;reflexivity.
   + eapply RadixScatterNextParallel.append;[exact Rank|]. eapply RadixScatterNextParallel.append with(h:=zip_done(built u)out);[|apply stitch].
     pose proof (@zipping A (RadixGatherDirectory.Zip u V) dz wz _ out Zip)as Z.
     unfold zip_job in Z;change (RadixScatterNextParallel.trail pos rules
        (equation(obj(rankbank(erase u)))(node(cmd RadixGatherDirectoryPorts.Zip)[obj(raw(original u));out]))dz wz(zip_done(built u)out))in Z.
     rewrite O,E,rank_layout in Z;exact Z.
 - destruct(tagged_shape t)as [HT KT],(original_shape u)as [HU KU];rewrite O in HU,KU.
   change (dr<=1+h*(6*RadixRankPorts.height(tagged t)+5))in DR.
   change (dz<=4*RadixRankPorts.height u+h+4*aw+7)in DZ.
   change (wz+4<=(h+4*aw+11)*RadixRankPorts.leaves u)in WZ.
   rewrite HT in DR;rewrite HU in DZ;rewrite KU in WZ;unfold wr;rewrite KT;fold H in DM,DR,DZ;fold K in WM,WZ|-*.
   assert (B:h*(2*(4*K-3)+3)<=h*(8*K+3))by(apply Nat.mul_le_mono_l;lia);split;lia.
Qed.
Theorem guarded_instruction {A:Set} aw f h t(rest o:term sym A):Some t=RadixOccurrenceGroups.pack_rows h(seq_of t)->
 length(seq_of t)<=2^h ->length(seq_of t)<=2^f->Forall(fixed aw)(seq_of t)->
 let b:=RadixGatherDirectoryBatch.batch h t in let H:=RadixPartition.height t in let K:=RadixPartition.leaves t in
 RadixLevelDriver.good aw f b /\ exists d w,RadixScatterNextParallel.trail pos rules(start aw f h t rest o)d w
 (equation(RadixLevelDriver.instruction aw f b rest)o) /\
 d<=3*H+1+1+(1+h*(6*H+5))+(4*H+h+4*aw+7)+2 /\
 w<=4*K+1+(1+h*(8*K+3))+(h+4*aw+11)*K+2.
Proof.
 intros Packed C F W b H K;split;[apply RadixGatherDirectoryBatch.ready;assumption|].
 destruct(@construct A aw f h t rest o W)as [d [w [Run Costs]]];exists d,w;split;[|exact Costs].
 unfold b,RadixLevelDriver.instruction,RadixGatherDirectoryBatch.batch;cbn [RadixLevelDriver.home RadixLevelDriver.queries RadixLevelDriver.requests].
 rewrite(@RadixGatherDirectoryBatch.aligned_sites h t Packed C);unfold RadixLevelDriver.field_tail.
 unfold assembled in Run;rewrite asks_layout,sites_layout in Run;exact Run.
Qed.
Theorem instruction {A:Set} aw f h t(rest o:term sym A):Some t=RadixOccurrenceGroups.pack_rows h(seq_of t)->
 length(seq_of t)<=2^h ->length(seq_of t)<=2^f->Forall(fixed aw)(seq_of t)->
 let b:=RadixGatherDirectoryBatch.batch h t in let H:=RadixPartition.height t in let K:=RadixPartition.leaves t in
 RadixLevelDriver.good aw f b /\ exists d w,RAMPortTrace.path pos rules(start aw f h t rest o)d w
 (equation(RadixLevelDriver.instruction aw f b rest)o) /\
 d<=3*H+1+1+(1+h*(6*H+5))+(4*H+h+4*aw+7)+2 /\
 w<=4*K+1+(1+h*(8*K+3))+(h+4*aw+11)*K+2.
Proof. intros H1 H2 H3 H4;destruct (@guarded_instruction A aw f h t rest o H1 H2 H3 H4) as [Good[d[w[R B]]]].
 split;[exact Good|exists d,w;split;[apply RadixScatterNextParallel.actual,R|exact B]]. Qed.

Print Assumptions construct.
Print Assumptions instruction.
