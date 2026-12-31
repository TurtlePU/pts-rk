From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool.
From PTSrk.ExplicitPTS Require Import NetWords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixCompactBase RadixCompactHandoffHost RadixCompactHandoffRun RadixRAMTreeEntry.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module H:=RadixCompactHandoffPorts.
Definition rank g:=match g with H.Check=>0|H.Rows=>1|H.Frame=>2|H.Scope=>3|H.Syntax=>4|H.Relocate=>5|H.Annotate=>6|H.Index=>7|H.Records=>8|H.Prepare=>9|H.Requests=>10 end.
Definition physical_gate g:=nth(rank g)(RadixRAMTreeEntry.stacktags false)(RadixRAMRequests.New RadixRAMRequests.Open).
Lemma stack:map physical_gate H.gates=RadixRAMTreeEntry.stacktags false.
Proof. reflexivity. Qed.
Definition symbols:=[H.Ready;H.Context;H.Continue;H.Visit;H.Returned;H.NativeReady]++map H.Gate H.gates++
 [H.Enter;H.Ordinary;H.JobNil;H.WordNil;H.Emitted;H.Carry;H.Private;H.Jobs;H.Finish].
Lemma full x:In x symbols.
Proof. destruct x;try destruct k;cbn;tauto. Qed.
Section Machine.
Variable b:nat.
Local Abbreviation root:=(@RadixCompactBase.label b).
Local Abbreviation emit:=(@RadixCompactBase.front b).
Local Abbreviation src:=(@RadixCompactBase.source b).
Local Abbreviation dst:=(@RadixCompactBase.dest b).
Definition core:=@RadixCompactRecodeHost.label root.
Local Abbreviation prior:=(@RadixCompactRecodeHost.Old root).
Definition rp:=RadixCompactRecodeHost.pos(@RadixCompactBase.pos b).
Definition ra:=RadixCompactRecodeHost.aux(@RadixCompactBase.aux b).
Definition rt:=@RadixCompactRecodeHost.table root(@RadixCompactBase.table b)src dst(@RadixCompactBase.head_at b).
Definition recode:=RadixCompactRecodeHost.installed src dst.
Definition left(s:RadixCompactWidthHost.label b):=prior(@RadixCompactBase.width b s).
Definition release(s:RadixCompactRelease.label b):=prior(@RadixCompactBase.old b s).
Definition engine(s:RadixCompactHost.label):=prior(emit s).
Definition task s:=engine(RadixCompactHost.tree(RadixRAMTreeLoop.job s)).
Definition at_ x:core:=match x with
 |H.Ready=>left(@RadixCompactWidthHost.ready b)
 |H.Context=>left(@RadixCompactWidthHost.front b(RadixRAMTreeWidth.Old RadixOrdinaryRawHost.Context))
 |H.Continue=>left(@RadixCompactWidthHost.next b)
 |H.Visit=>recode(RadixRAMTreeRecode.Control RadixRAMTreeRecode.Visit)
 |H.Returned=>recode(RadixRAMTreeRecode.Control RadixRAMTreeRecode.Returned)
 |H.NativeReady=>task(RadixRAMTreeEntry.mem RadixBackendStream.native_ready)
 |H.Gate g=>task(physical_gate g)
 |H.Enter=>engine(RadixCompactHost.ctl RadixCompactListRules.Enter)
 |H.Ordinary=>engine(RadixCompactHost.tree(RadixRAMTreeLoop.New RadixRAMTreeLoop.Ordinary))
 |H.JobNil=>engine(RadixCompactHost.row RadixPoolEmit.Nil)
 |H.WordNil=>engine(RadixCompactHost.native(RadixRAMTrie.hd NetWords.E))
 |H.Emitted=>engine(RadixCompactHost.ctl RadixCompactListRules.Emitted)
 |H.Carry=>engine(RadixCompactHost.ctl RadixCompactListRules.Carry)
 |H.Private=>engine(RadixCompactHost.ctl RadixCompactListRules.Private)
 |H.Jobs=>release(@RadixCompactRelease.C b RadixCompactRelease.Jobs)
 |H.Finish=>release(@RadixCompactRelease.C b RadixCompactRelease.Finish)end.
Definition eq_at(s:core)(x:H.shared):{s=at_ x}+{s<>at_ x}.
Proof. destruct x;try destruct k;RadixPortFallback.decide_tag. Defined.
Definition view:=RadixPortFallback.find_tag symbols at_ eq_at.
Lemma at_inv s x:view s=Some x->at_ x=s.
Proof. apply RadixPortFallback.exact_tag. Qed.
Lemma at_ref x:view(at_ x)=Some x.
Proof. apply RadixPortFallback.reflect_tag;[apply full|intros [] [];repeat match goal with g:H.gate|-_=>destruct g end;intro E;first[reflexivity|discriminate E]]. Qed.
Lemma polarity x:rp(at_ x)=H.pos(H.Existing x).
Proof. destruct x;try destruct k;reflexivity. Qed.
Lemma degree x:ra(at_ x)=H.aux(H.Existing x).
Proof. destruct x;try destruct k;reflexivity. Qed.
Lemma vacant:rt(at_ H.Ready)(at_ H.Context)=None. Proof. reflexivity. Qed.
Lemma outlet:rt(at_ H.Emitted)(at_ H.Finish)=None. Proof. reflexivity. Qed.
Definition label:=@RadixCompactHandoffHost.label core.
Definition pos:=RadixCompactHandoffHost.pos rp.
Definition aux:=RadixCompactHandoffHost.aux ra.
Definition table:=RadixCompactHandoffHost.table rp ra rt at_ view.
Definition old:=@RadixCompactHandoffHost.old core.
Definition phase:=RadixCompactHandoffHost.phase at_.
Definition width s:=old(left s).
Definition jobs s:=old(engine s).
Definition back s:=old(release s).
Definition movement s:=old(recode s).
Definition collector:=@RadixCompactHandoffHost.gc core.
Definition bound:=Nat.max(Nat.max(Nat.max(24+S b)(Nat.max(Nat.max(Nat.max(Nat.max 32(Nat.max(12+b)20))20)12)20))4)24.
Theorem signature:rules_well_formed pos aux table bound.
Proof. apply(@RadixCompactHandoffHost.signature core rp ra rt at_ view at_inv polarity degree);
 apply(@RadixCompactRecodeHost.signature root _ _ _ src dst _ (@RadixCompactBase.src_inv b)(@RadixCompactBase.src_pos b)(@RadixCompactBase.src_aux b)(@RadixCompactBase.dst_pos b)(@RadixCompactBase.dst_aux b));
 apply RadixCompactBase.signature. Qed.
Lemma handoff p n z:H.table p n=Some z->table(phase p)(phase n)=Some(place phase z).
Proof. apply(@RadixCompactHandoffHost.active core rp ra rt at_ view at_ref vacant outlet). Qed.
Lemma recode_hit p n z:RadixRAMTreeRecode.table p n=Some z->table(movement p)(movement n)=Some(place movement z).
Proof. intro E;pose proof(@RadixCompactRecodeHost.active root (@RadixCompactBase.table b) src dst _ (@RadixCompactBase.src_ref b)p n z E)as R;
 pose proof(@RadixCompactHandoffHost.original core rp ra rt at_ view _ _ _ R)as P;now rewrite place_twice in P. Qed.
Lemma width_hit x y z:RadixCompactWidthHost.table x y=Some z->table(width x)(width y)=Some(place width z).
Proof. intro E;assert(R:rt(left x)(left y)=Some(place left z)).
 { change(option_map(place prior)(option_map(place (@RadixCompactBase.old b))(option_map(place (@RadixCompactRelease.Old b))(RadixCompactWidthHost.table x y)))=Some(place left z));
   rewrite E;cbn[option_map];now rewrite !place_twice. }
 pose proof(@RadixCompactHandoffHost.original core rp ra rt at_ view _ _ _ R)as P;now rewrite place_twice in P. Qed.
Lemma backend_hit x y z:RadixCompactHost.table b x y=Some z->table(jobs x)(jobs y)=Some(place jobs z).
Proof. intro E;pose proof(@RadixCompactBase.right_hit b x y z E)as B;
 assert(R:rt(engine x)(engine y)=Some(place engine z)).
 { change(option_map(place prior)(@RadixCompactBase.table b(emit x)(emit y))=Some(place engine z));rewrite B;cbn[option_map];now rewrite place_twice. }
 pose proof(@RadixCompactHandoffHost.original core rp ra rt at_ view _ _ _ R)as P;now rewrite place_twice in P. Qed.
Lemma back_hit x y z:RadixCompactRelease.table x y=Some z->table(back x)(back y)=Some(place back z).
Proof. intro E;assert(R:rt(release x)(release y)=Some(place release z)).
 { change(option_map(place prior)(option_map(place (@RadixCompactBase.old b))(RadixCompactRelease.table x y))=Some(place release z));rewrite E;cbn[option_map];now rewrite place_twice. }
 pose proof(@RadixCompactHandoffHost.original core rp ra rt at_ view _ _ _ R)as P;now rewrite place_twice in P. Qed.
Lemma untouched x y:left y<>at_ H.Context->left y<>at_ H.Finish->
 table(width x)(width y)=option_map(place width)(RadixCompactWidthHost.table x y).
Proof. intros NC NF;eapply eq_trans;[exact(@RadixCompactHandoffHost.unmodified core rp ra rt at_ view at_inv (left x)(left y) NC NF)|].
 change(option_map(place old)(option_map(place prior)(option_map(place (@RadixCompactBase.old b))(option_map(place (@RadixCompactRelease.Old b))(RadixCompactWidthHost.table x y))))=option_map(place width)(RadixCompactWidthHost.table x y)).
 destruct(RadixCompactWidthHost.table x y);[cbn[option_map];now rewrite !place_twice|reflexivity]. Qed.
Lemma master_table x y:let j:=fun s=>width(@RadixCompactWidthHost.base b(@RadixParkHost.old b(@RadixFinalPorts.master b s)))in
 table(j x)(j y)=option_map(place j)(RadixScatterNextMaster.table x y).
Proof. intro j;unfold j;rewrite untouched by discriminate;rewrite RadixCompactWidthHost.master_table;destruct(RadixScatterNextMaster.table x y);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Lemma native_table x y:let j:=fun s=>back(@RadixCompactRelease.final b(@RadixFinalPorts.native b s))in
 table(j x)(j y)=option_map(place j)(RadixLevelHost.table x y).
Proof. intro j;change(table(width(@RadixCompactWidthHost.base b(@RadixParkHost.old b(@RadixFinalPorts.native b x))))(width(@RadixCompactWidthHost.base b(@RadixParkHost.old b(@RadixFinalPorts.native b y))))=option_map(place j)(RadixLevelHost.table x y));
 rewrite untouched by discriminate;rewrite RadixCompactWidthHost.native_table;destruct(RadixLevelHost.table x y);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
End Machine.
Print Assumptions signature.
