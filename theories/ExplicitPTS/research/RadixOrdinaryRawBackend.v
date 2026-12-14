From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals CompactScope CompactRecords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryRawHost RadixOperandForest.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryBackend RadixOrdinaryRawRun RadixOrdinaryLift RadixPositionFlow RadixOrdinaryRecords RadixOrdinaryIndex RadixOrdinaryDirectory RadixOrdinaryLookup.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition left {U:Set}(s:term RadixOrdinaryFinalHost.label U):=rename before s.
Definition right {U:Set}(s:term RadixOrdinaryRawPorts.label U):=rename after s.
Definition data {U:Set} d(xs:list(term label U)):=node(after(to_right(D d)))xs.
Lemma bytes {U:Set} bs:right(@RadixOrdinaryRawRun.source_word U false bs)=left(rename RadixOrdinaryIndex.front(RadixArgumentFlow.bytes bs)).
Proof. induction bs;[reflexivity|change(@data U (WordBit a)[right(RadixOrdinaryRawRun.source_word false bs)]=data(WordBit a)[left(rename RadixOrdinaryIndex.front(RadixArgumentFlow.bytes bs))]);now rewrite IHbs]. Qed.
Lemma words {U:Set} w ts:right(@RadixOrdinaryRawRun.words U w ts)=left(RadixOrdinaryIndex.wordchain w ts).
Proof. induction ts;[reflexivity|change(@data U WordCons[right(RadixOrdinaryRawRun.source_word false(RadixDepthForest.encoded w a));right(RadixOrdinaryRawRun.words w ts)]=data WordCons[left(rename RadixOrdinaryIndex.front(RadixArgumentFlow.bytes(RadixDepthForest.encoded w a)));left(RadixOrdinaryIndex.wordchain w ts)]);now rewrite bytes,IHts]. Qed.
Lemma address {U:Set} bs:right(@RadixOrdinaryRawRun.source_word U true bs)=left(rename RadixOrdinaryIndex.calc(RadixSpanWalk.word bs)).
Proof. induction bs;[reflexivity|change(@data U (RangeBit a)[right(RadixOrdinaryRawRun.source_word true bs)]=data(RangeBit a)[left(rename RadixOrdinaryIndex.calc(RadixSpanWalk.word bs))]);now rewrite IHbs]. Qed.
Lemma ranges {U:Set} zs:right(@RadixOrdinaryRawRun.ranges U zs)=left(RadixOrdinaryIndex.ranges zs).
Proof. induction zs as[|[p q]zs IH];[reflexivity|change(@data U RangeCons[right(RadixOrdinaryRawRun.source_word true p);right(RadixOrdinaryRawRun.source_word true q);right(RadixOrdinaryRawRun.ranges zs)]=data RangeCons[left(rename RadixOrdinaryIndex.calc(RadixSpanWalk.word p));left(rename RadixOrdinaryIndex.calc(RadixSpanWalk.word q));left(RadixOrdinaryIndex.ranges zs)]);now rewrite !address,IH]. Qed.
Definition prep {U:Set} w mode x lib m rs rr(h bank o:term RadixOrdinaryHost.label U):=place before(RadixOrdinaryBackend.output w mode x lib m rs rr h bank o).
Definition cargo {U:Set} w mode x lib m rs rr(h bank o:term RadixOrdinaryHost.label U):=let f:=S(S w)in let ts:=RadixOrdinaryNames.trees lib x in let pack:=@RadixOrdinaryBackend.retained U w mode x lib h bank o in let es:=RadixPositionTable.rows f rs ts in let ds:=RadixOrdinaryDirectory.links x lib in
 node Keep[left(RadixOrdinaryIndex.db(RadixOrdinaryDirectory.database w x lib));left(RadixOrdinaryIndex.db(RadixPositionTable.position_db f rs ts));left(RadixOrdinaryIndex.sources w ds);left(RadixOrdinaryIndex.rows es);left(RadixOrdinaryIndex.flags es);left(pack(RadixSpanBank.store m));left(RadixOrdinaryIndex.vals rr);left(RadixOrdinaryIndex.vals(RadixOrdinaryBackend.sizes f ts));left(RadixOrdinaryBackend.num w(RadixOrdinaryForest.count x));left(RadixOrdinaryBackend.num w(RadixArgumentLayout.total(RadixOrdinaryBudget.roots lib x)));left(RadixOrdinaryBackend.parked w mode x h bank o)].
Definition claimed {U:Set} w mode x lib m rs rr(h bank o:term RadixOrdinaryHost.label U)t next:=equation(node(after(RadixOrdinaryRawPorts.Machine(RadixRAMBuild.New RadixRAMBuild.Built)))[right(RadixOrdinaryRawRun.raw_db t);right(RadixOrdinaryRawRun.dest next)])(cargo w mode x lib m rs rr h bank o).
Lemma bytes0 {U:Set} w f mode x lib(h bank o:term RadixOrdinaryHost.label U):RadixOrdinaryBackend.retained w mode x lib h bank o(RadixSpanWalk.word(digits f 0))=rename RadixOrdinaryIndex.calc(RadixSpanWalk.word(digits f 0)).
Proof. unfold RadixOrdinaryBackend.retained;rewrite RadixOrdinaryNames.dground;unfold RadixOrdinaryNames.dest;now rewrite rename_twice. Qed.
Definition result {U:Set} w mode x lib m rs rr(h bank o:term RadixOrdinaryHost.label U)t next:=let f:=S(S w)in let ts:=RadixOrdinaryNames.trees lib x in let pack:=@RadixOrdinaryBackend.retained U w mode x lib h bank o in let es:=RadixPositionTable.rows f rs ts in let ds:=RadixOrdinaryDirectory.links x lib in
 let n:=RadixOrdinaryBackend.num w(RadixOrdinaryForest.count x) in let k:=RadixOrdinaryBackend.num w(RadixArgumentLayout.total(RadixOrdinaryBudget.roots lib x))in
 let archived:=node Archive[right(RadixOrdinaryRawRun.dest next);left(RadixOrdinaryIndex.sources w ds);left(RadixOrdinaryIndex.rows es);left(RadixOrdinaryIndex.flags es);left(pack(RadixSpanBank.store m));left(RadixOrdinaryIndex.vals rr);left(RadixOrdinaryIndex.vals(RadixOrdinaryBackend.sizes f ts));left n;left k]in
 let bring:=fun t=>left(rename RadixOrdinaryFinalHost.Prep t)in
 equation(node(before(RadixOrdinaryFinalHost.Prep(RadixOrdinaryHost.ars(RadixPoolHost.ready mode))))[bring(RadixOrdinarySteps.src x);bring h;bring bank])
 (node Context[right(RadixOrdinaryRawRun.raw_db t);left(RadixOrdinaryIndex.db(RadixOrdinaryDirectory.database w x lib));left(RadixOrdinaryIndex.db(RadixPositionTable.position_db f rs ts));archived;left n;bring o]).
Lemma release {U:Set} w mode x lib m rs rr(h bank o:term RadixOrdinaryHost.label U)t next:
 RadixBackendWire.path pos table(claimed w mode x lib m rs rr h bank o t next)3 3(result w mode x lib m rs rr h bank o t next).
Proof. do 2(eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|]);apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity. Qed.
Lemma token_g {U V:Set} bs(f:U->term label V):sub_term f(right(@RadixOrdinaryRawRun.source_word U false bs))=right(RadixOrdinaryRawRun.source_word false bs).
Proof. induction bs;[reflexivity|change(@data V (WordBit a)[sub_term f(right(RadixOrdinaryRawRun.source_word false bs))]=data(WordBit a)[right(RadixOrdinaryRawRun.source_word false bs)]);now rewrite IHbs]. Qed.
Lemma inputs_g {U V:Set} w ts(f:U->term label V):sub_term f(right(@RadixOrdinaryRawRun.words U w ts))=right(RadixOrdinaryRawRun.words w ts).
Proof. induction ts;[reflexivity|change(@data V WordCons[sub_term f(right(RadixOrdinaryRawRun.source_word false(RadixDepthForest.encoded w a)));sub_term f(right(RadixOrdinaryRawRun.words w ts))]=data WordCons[right(RadixOrdinaryRawRun.source_word false(RadixDepthForest.encoded w a));right(RadixOrdinaryRawRun.words w ts)]);now rewrite IHts,token_g]. Qed.
Lemma source_g {U V:Set} bs(f:U->term label V):sub_term f(right(@RadixOrdinaryRawRun.source_word U true bs))=right(RadixOrdinaryRawRun.source_word true bs).
Proof. induction bs;[reflexivity|change(@data V (RangeBit a)[sub_term f(right(RadixOrdinaryRawRun.source_word true bs))]=data(RangeBit a)[right(RadixOrdinaryRawRun.source_word true bs)]);now rewrite IHbs]. Qed.
Lemma span_g {U V:Set} zs(f:U->term label V):sub_term f(right(@RadixOrdinaryRawRun.ranges U zs))=right(RadixOrdinaryRawRun.ranges zs).
Proof. induction zs as[|[p e]zs IH];[reflexivity|change(@data V RangeCons[sub_term f(right(RadixOrdinaryRawRun.source_word true p));sub_term f(right(RadixOrdinaryRawRun.source_word true e));sub_term f(right(RadixOrdinaryRawRun.ranges zs))]=data RangeCons[right(RadixOrdinaryRawRun.source_word true p);right(RadixOrdinaryRawRun.source_word true e);right(RadixOrdinaryRawRun.ranges zs)]);now rewrite !source_g,IH]. Qed.
Theorem attach {U:Set} w b mode x lib m rs rr(h bank o:term RadixOrdinaryHost.label U):
 logical x=library_node lib->T.width_ok b(@drawing U x)->RadixArgumentLayout.legal_file lib->b<w->2<=w->2*RadixOrdinaryForest.count x<=2^w->
 let f:=S(S w)in let ts:=RadixOrdinaryNames.trees lib x in exists t next d,RadixRAMBuild.registered f(RadixOrdinaryRecords.bank f ts)t /\
 length next=f /\number next=length(RadixOrdinaryRecords.bank f ts) /\RadixBackendWire.path pos table(prep w mode x lib m rs rr h bank o)d d(result w mode x lib m rs rr h bank o t next) /\
 d<=2*(12*f+26)*RadixOrdinaryForest.count x+2*f+11.
Proof. intros Eq Width Scope Gap Two Cap f ts;set(zs:=RadixSpanBank.sites 0 ts);set(pack:=@RadixOrdinaryBackend.retained U w mode x lib h bank o);set(rest:=cargo w mode x lib m rs rr h bank o).
 pose proof(@RadixOrdinaryBackend.clean_words U w b lib x Eq Width Scope Gap Two)as Safe;
 assert(Size:S(length(RadixInternBank.source ts))<=2*RadixOrdinaryForest.count x)by(unfold ts;rewrite RadixOrdinaryNames.spelled,RadixArgumentLayout.text_length;apply RadixOrdinaryBudget.capacity,Eq).
 assert(L:length(RadixInternBank.source ts)<2^f)by(unfold f;cbn[Nat.pow];lia).
 destruct(@RadixOrdinaryRawRun.raw_directory unit w ts(var tt)Two Safe L)as(t&next&d&D&W&N&Run&C).
 pose proof(@RadixOrdinaryLift.active _ _ _ _ after(fun _:unit=>rest)RadixOrdinaryRawPorts.pos pos RadixOrdinaryRawPorts.table table rsign after_hit _ _ _ _ Run)as Physical.
 change(RadixBackendWire.path pos table(equation(sub_term(fun _:unit=>rest)(right(RadixOrdinaryRawRun.words w(RadixInternBank.source ts))))(node(after(RadixOrdinaryRawPorts.C RadixOrdinaryRawPorts.Zip))[sub_term(fun _:unit=>rest)(right(RadixOrdinaryRawRun.ranges(map(RadixSpanBank.interval_at f)zs)));node(after(RadixOrdinaryRawPorts.C RadixOrdinaryRawPorts.Build))[sub_term(fun _:unit=>rest)(right(RadixOrdinaryRawRun.source_word true(digits f 0)));rest]]))d d
 (equation(node(after(RadixOrdinaryRawPorts.Machine(RadixRAMBuild.New RadixRAMBuild.Built)))[sub_term(fun _:unit=>rest)(right(RadixOrdinaryRawRun.raw_db t));sub_term(fun _:unit=>rest)(right(RadixOrdinaryRawRun.dest next))])rest))in Physical.
 rewrite inputs_g,span_g,source_g in Physical.
 pose proof(@RadixOrdinaryLift.ground _ _ unit U after(fun X=>@RadixOrdinaryRawRun.raw_db X t)(fun _:unit=>rest)(fun X Y k=>@RadixOrdinaryRawRun.db_store_g X Y t k))as DB0;
 pose proof(@RadixOrdinaryLift.ground _ _ unit U after(fun X=>@RadixOrdinaryRawRun.dest X next)(fun _:unit=>rest)(fun X Y k=>@RadixOrdinaryRawRun.db_word_g X Y next k))as DW;
 change(sub_term(fun _:unit=>rest)(@right unit(RadixOrdinaryRawRun.raw_db t))=@right U(RadixOrdinaryRawRun.raw_db t))in DB0;change(sub_term(fun _:unit=>rest)(@right unit(RadixOrdinaryRawRun.dest next))=@right U(RadixOrdinaryRawRun.dest next))in DW;rewrite DB0,DW in Physical;rewrite words,ranges,address in Physical.
 assert(Es:map(RadixSpanBank.interval_at f)zs=map(@fst _ _)(RadixPositionTable.rows f rs ts))by(unfold RadixPositionTable.rows;rewrite map_map;reflexivity).
 rewrite Es,RadixOrdinaryIndex.bounds_rows in Physical.
 exists t,next,(1+(d+3));split;[exact D|];split;[exact W|];split;[exact N|];split.
 - unfold prep,RadixOrdinaryBackend.output,RadixOrdinaryIndex.stored;rewrite bytes0;eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|];eapply RadixBackendWire.link;[exact Physical|apply release].
 - assert(length(RadixOrdinaryRecords.bank f ts)=length(RadixInternBank.source ts))by(unfold RadixOrdinaryRecords.bank;rewrite length_map;apply RadixPositionTable.token_count);fold f in C;nia. Qed.
Print Assumptions attach.
Definition begin_ {U:Set} w mode x(h bank o:term RadixOrdinaryHost.label U):=place before(RadixOrdinaryBackend.from_prep(RadixOrdinaryFlow.input w mode(drawing x)h bank o)).
Theorem connected {U:Set} w b mode x lib(h bank o:term RadixOrdinaryHost.label U):logical x=library_node lib->T.width_ok b(@drawing U x)->RadixArgumentLayout.legal_file lib->b<w->2<=w->2*RadixOrdinaryForest.count x<=2^w->
 let f:=S(S w)in let ts:=RadixOrdinaryNames.trees lib x in exists m rs rr ids t next d,
 RadixInternKeys.valid f m rs /\Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\
 RadixOrdinaryLookup.faithful ts f rs ids /\RadixOrdinaryLookup.exact_names ts ids /\RadixRAMBuild.registered f(RadixOrdinaryRecords.bank f ts)t /\
 length next=f /\number next=length(RadixOrdinaryRecords.bank f ts) /\RadixBackendWire.path pos table(begin_ w mode x h bank o)d d(result w mode x lib m rs rr h bank o t next) /\
 d<=4*agents(@drawing U x)+(53*w+2*b+334+114*f)*RadixOrdinaryForest.count x+7*w+4*f+62.
Proof. intros Eq Width Scope Gap Two Cap f ts;
 destruct(@RadixOrdinaryBackend.connected U w b mode x lib h bank o Eq Width Scope Gap Two Cap)as(m&rs&rr&ids&d&Good&Roots&Align&Law&First&Cost);
 destruct(@attach U w b mode x lib m rs rr h bank o Eq Width Scope Gap Two Cap)as(t&next&e&Reg&W&Count&Last&Spend).
 pose proof(@RadixOrdinaryLift.active _ _ U U before var RadixOrdinaryFinalHost.pos pos RadixOrdinaryFinalHost.table table(fun _=>eq_refl)before_hit _ _ _ _ First)as Start;
 unfold graft in Start;rewrite !graph_id in Start;exists m,rs,rr,ids,t,next,(d+e);split;[exact Good|];split;[exact Roots|];split;[exact Align|];split;[exact Law|];split;[exact Reg|];split;[exact W|];split;[exact Count|];split;[eapply RadixBackendWire.link;[exact Start|exact Last]|];fold f in Cost,Spend;nia. Qed.
Print Assumptions connected.
