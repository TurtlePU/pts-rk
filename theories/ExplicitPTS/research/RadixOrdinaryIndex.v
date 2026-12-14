From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals CompactScope CompactRecords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryFinalHost.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryOverwrite RadixOrdinaryCompare RadixPositionFlow RadixPositionScan RadixDepthFlow RadixOrdinaryLift RadixOrdinaryNames RadixOrdinarySteps.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition depth s:=base(RadixPositionPorts.Old s).
Definition calc s:=depth(RadixDepthHost.Base(RadixJointNameHost.Calc s)).
Definition front s:=depth(RadixDepthHost.Base(RadixJointNameHost.Input s)).
Definition joint s:=depth(RadixDepthHost.Base s).
Definition wordchain {U:Set} w ts:=rename front(@RadixArgumentFlow.words U w ts RadixJointInput.nil).
Definition scopeflags {U:Set} bs:=rename depth(@RadixDepthFlow.bs U bs).
Definition vals {U:Set} ids:=rename calc(@RadixSpanWalk.words U ids).
Definition ranges {U:Set} es:=rename calc(@RadixSpanWalk.ranges U es).
Definition sources {U:Set} w ds:=rename base(@RadixPositionScan.directory U w ds).
Definition rows {U:Set} es:=rename base(@RadixPositionScan.ids U es).
Definition spans {U:Set} es:=rename base(@RadixPositionScan.spans U es).
Definition flags {U:Set} es:=rename base(@RadixPositionScan.flags U es).
Definition db {U:Set} t:=rename base(@RadixPositionScan.store U t).
Definition build {U:Set} s(xs:list(term label U)):=node(base(RadixPositionPorts.C s))xs.
Definition names {U:Set} w ts(m r ids zero ends spans dir n k park:term label U):=equation(node(joint(RadixJointNameHost.Calc(RadixSpanWalk.C RadixSpanWalk.Located)))[m;r;ids;zero;ends;spans])(node(joint(RadixJointNameHost.C RadixJointNameHost.Saved))[wordchain w(RadixDepthForest.text ts);dir;n;k;park]).
Definition checked {U:Set} w ts(m r ids zero ends spans dir n k park:term label U):=equation(node(depth(RadixDepthHost.installed(RadixDepthPorts.C RadixDepthPorts.Done)))[wordchain w(RadixDepthForest.text ts);scopeflags(RadixDepthForest.bank ts)])(node(depth RadixDepthHost.Hold)[m;r;ids;zero;ends;spans;dir;n;k;park]).
Definition stored {U:Set} w ts es ds(m r zero ends n k park:term label U):=let t:=RadixPositionTable.fill es RadixRAMTrie.Empty in let origin:=RadixPositionTable.raw_fill w ds RadixRAMTrie.Empty in
 equation(build RadixPositionPorts.DirBuilt[db origin;sources w ds])(build RadixPositionPorts.Saved[db t;rows es;spans es;flags es;wordchain w(RadixDepthForest.text ts);m;r;zero;ends;n;k;park]).
Lemma depth_active p n g:RadixDepthHost.table p n=Some g->table(depth p)(depth n)=Some(place depth g).
Proof. intro E;pose proof(@base_active _ _ _ (@RadixPositionPorts.front_hit _ _ _ E))as G;now rewrite place_twice in G. Qed.
Lemma token_g {U V:Set} w ts(f:U->term label V):sub_term f(rename depth(@RadixDepthFlow.old U w ts))=wordchain w ts.
Proof. unfold RadixDepthFlow.old,RadixJointNames.old;rewrite !rename_twice;change(fun s=>depth(RadixDepthHost.Base(RadixJointNameHost.Input s)))with front;
 unfold wordchain;change(front)with(fun s=>Prep(RadixOrdinaryHost.ars s));rewrite <-(rename_twice RadixOrdinaryHost.ars Prep),<-(rename_twice RadixOrdinaryHost.ars Prep);
 apply(@RadixOrdinaryLift.ground _ _ _ _ Prep(fun X=>@RadixOrdinarySteps.data X w ts));intros;apply RadixOrdinarySteps.data_ground. Qed.
Lemma fground {U V:Set} bs(f:U->term label V):sub_term f(rename depth(@RadixDepthFlow.bs U bs))=scopeflags bs.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ depth(fun X=>@RadixDepthFlow.bs X bs));intros;apply RadixDepthFlow.flag_bits. Qed.
Lemma depth_check {U:Set} w ts(m r ids z ends span dir n k park:term label U):2<=w->Forall(fun t=>token_word t<2^(S(S w)))(RadixDepthForest.text ts)->exists d,
 RadixBackendWire.path pos table(names w ts m r ids z ends span dir n k park)d d(checked w ts m r ids z ends span dir n k park)/\d<=(4*w+17)*length(RadixDepthForest.text ts)+4.
Proof. intros Two Fits;destruct(@RadixDepthFlow.scan (term label U)w ts Two Fits(var m)(var r)(var ids)(var z)(var ends)(var span)(var dir)(var n)(var k)(var park))as[d[P C]];
 pose proof(@RadixOrdinaryLift.active _ _ _ _ depth(fun v:term label U=>v)RadixDepthHost.pos pos RadixDepthHost.table table(fun _=>eq_refl)depth_active _ _ _ _ P)as Run;unfold graft,RadixDepthFlow.old_result,RadixDepthFlow.completed,RadixDepthFlow.carrying in Run;
 cbn[place sub_graph RadixDepthFlow.di rename sub_term map]in Run;rewrite !token_g,fground in Run;exists d;auto. Qed.
Lemma return_flags {U:Set} es:scopeflags(map RadixPositionTable.closed0 es)=@flags U es.
Proof. unfold flags,scopeflags,depth;rewrite <-(rename_twice RadixPositionPorts.Old base);now rewrite RadixPositionFlow.flag_rows. Qed.
Lemma span_word {U:Set} bs:rename calc(@RadixSpanWalk.word U bs)=rename base(RadixPositionScan.word RadixPositionPorts.Span bs).
Proof. induction bs;[reflexivity|change(@node label U(calc(RadixSpanWalk.K(RadixSpanWalk.B.K(RadixSpanWalk.N.K(RadixSpanWalk.S.K(RadixSpanWalk.P.Bit a))))))[rename calc(RadixSpanWalk.word bs)]=@node label U(base(RadixPositionPorts.Old(RadixPositionPorts.head(RadixPositionPorts.Bit RadixPositionPorts.Span a))))[rename base(RadixPositionScan.word RadixPositionPorts.Span bs)]);now rewrite IHbs]. Qed.
Lemma name_words {U:Set} es:vals(map RadixPositionTable.name es)=@rows U es.
Proof. induction es;[reflexivity|]. change(@node label U(calc(RadixSpanWalk.K(RadixSpanWalk.B.K(RadixSpanWalk.N.K(RadixSpanWalk.S.C RadixSpanWalk.S.Cons)))))[rename calc(RadixSpanWalk.word(RadixPositionTable.name a));vals(map RadixPositionTable.name es)]=@node label U(base(RadixPositionPorts.Old(RadixPositionPorts.head RadixPositionPorts.Cons)))[rename base(RadixPositionScan.word RadixPositionPorts.Span(RadixPositionTable.name a));rows es]);now rewrite span_word,IHes. Qed.
Lemma bounds_rows {U:Set} es:ranges(map(@fst _ _)es)=@spans U es.
Proof. induction es as[|[[p q][i b]]es IH];[reflexivity|]. change(@node label U(base(RadixPositionPorts.Old(RadixPositionPorts.head RadixPositionPorts.Range)))[rename calc(RadixSpanWalk.word p);rename calc(RadixSpanWalk.word q);ranges(map(@fst _ _)es)]=@node label U(base(RadixPositionPorts.Old(RadixPositionPorts.head RadixPositionPorts.Range)))[rename base(RadixPositionScan.word RadixPositionPorts.Span p);rename base(RadixPositionScan.word RadixPositionPorts.Span q);spans es]);now rewrite !span_word,IH. Qed.
Lemma digit_ground {U V:Set} kind bs(f:U->term label V):
 sub_term f(rename base(@RadixPositionScan.word U kind bs))=rename base(RadixPositionScan.word kind bs).
Proof. induction bs;[reflexivity|change(@node label V(base(RadixPositionPorts.Old(RadixPositionPorts.head(RadixPositionPorts.Bit kind a))))[sub_term f(rename base(RadixPositionScan.word kind bs))]=@node label V(base(RadixPositionPorts.Old(RadixPositionPorts.head(RadixPositionPorts.Bit kind a))))[rename base(RadixPositionScan.word kind bs)]);now rewrite IHbs]. Qed.
Lemma row_ground {U V:Set} es(f:U->term label V):sub_term f(@rows U es)=rows es.
Proof. induction es;[reflexivity|unfold rows in *;cbn [RadixPositionScan.ids RadixPositionPorts.old rename map sub_term];now rewrite digit_ground,IHes]. Qed.
Lemma range_ground {U V:Set} es(f:U->term label V):sub_term f(@spans U es)=spans es.
Proof. induction es;[reflexivity|unfold spans in *;cbn [RadixPositionScan.spans RadixPositionPorts.old rename map sub_term];now rewrite !digit_ground,IHes]. Qed.
Lemma flag_ground {U V:Set} es(f:U->term label V):sub_term f(@flags U es)=flags es.
Proof. induction es;[reflexivity|unfold flags in *;cbn [RadixPositionScan.flags RadixPositionPorts.old rename map sub_term];now rewrite IHes]. Qed.
Lemma table_ground {U V:Set} t(f:U->term label V):sub_term f(@db U t)=db t.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ base(fun X=>@RadixPositionScan.store X t));intros;apply RadixPositionScan.ground_store. Qed.
Definition zipper {U:Set} es t(o:term label U):=equation(rows es)(build RadixPositionPorts.Zip[spans es;flags es;db t;o]).
Definition indexed {U:Set} es t(o:term label U):=equation(build RadixPositionPorts.Built[db t;rows es;spans es;flags es])o.
Lemma zip_trace {U:Set} f es(o:term label U):Forall(RadixPositionScan.full f)es->NoDup(RadixPositionTable.keys es)->exists d,
 RadixBackendWire.path pos table(zipper es RadixRAMTrie.Empty o)d d(indexed es(RadixPositionTable.fill es RadixRAMTrie.Empty)o) /\ d<=(9*f+16)*length es+3.
Proof. intros Width Fresh;destruct(@RadixPositionScan.build unit f es Width Fresh RadixRAMTrie.Empty(var tt)(RadixRAMTrie.empty f)(fun k _=>RadixRAMTrie.empty_read k))as[d[P C]];
 pose proof(@RadixOrdinaryLift.active _ _ _ _ base(fun _:unit=>o)RadixPositionPorts.pos pos RadixPositionPorts.table table(fun _=>eq_refl)base_active _ _ _ _ P)as Run;
 change(RadixBackendWire.path pos table(equation(sub_term(fun _:unit=>o)(rows es))(build RadixPositionPorts.Zip[sub_term(fun _:unit=>o)(spans es);sub_term(fun _:unit=>o)(flags es);db RadixRAMTrie.Empty;o]))d d
 (equation(build RadixPositionPorts.Built[sub_term(fun _:unit=>o)(db(RadixPositionTable.fill es RadixRAMTrie.Empty));sub_term(fun _:unit=>o)(rows es);sub_term(fun _:unit=>o)(spans es);sub_term(fun _:unit=>o)(flags es)])o))in Run;
 rewrite !row_ground,!range_ground,!flag_ground,table_ground in Run;exists d;auto. Qed.
Definition map_start {U:Set} w ds(o:term label U):=equation(sources w ds)(build RadixPositionPorts.MapDir[db RadixRAMTrie.Empty;o]).
Definition map_end {U:Set} w ds(o:term label U):=equation(build RadixPositionPorts.DirBuilt[db(RadixPositionTable.raw_fill w ds RadixRAMTrie.Empty);sources w ds])o.
Lemma source_ground {U V:Set} w ds(f:U->term label V):sub_term f(@sources U w ds)=sources w ds.
Proof. induction ds;[reflexivity|unfold sources in *;cbn [RadixPositionScan.directory RadixPositionPorts.old rename map sub_term];now rewrite !digit_ground,IHds]. Qed.
Lemma map_trace {U:Set} w ds(o:term label U):exists d,RadixBackendWire.path pos table(map_start w ds o)d d(map_end w ds o) /\d<=(11*w+20)*length ds+1.
Proof. destruct(@RadixOrdinaryOverwrite.directory unit w ds RadixRAMTrie.Empty(var tt)(RadixRAMTrie.empty w)(@RadixOrdinaryOverwrite.empty_sized w))as[d[P C]];
 pose proof(@RadixOrdinaryLift.active _ _ _ _ installed(fun _:unit=>o)RadixOrdinaryOverwrite.pos pos RadixOrdinaryOverwrite.table table polarity active _ _ _ _ P)as Run;
 unfold graft,RadixOrdinaryOverwrite.go,RadixOrdinaryOverwrite.done_ in Run;cbn [place sub_graph map sub_term rename]in Run;unfold RadixOrdinaryOverwrite.rows,RadixOrdinaryOverwrite.store in Run;rewrite !rename_twice in Run;
 change(RadixBackendWire.path pos table(equation(sub_term(fun _:unit=>o)(sources w ds))(build RadixPositionPorts.MapDir[db RadixRAMTrie.Empty;o]))d d(equation(build RadixPositionPorts.DirBuilt[sub_term(fun _:unit=>o)(db(RadixPositionTable.raw_fill w ds RadixRAMTrie.Empty));sub_term(fun _:unit=>o)(sources w ds)])o))in Run;rewrite !source_ground,table_ground in Run;exists d;auto. Qed.
Theorem directories {U:Set} w f ts es ds(m r z ends n k park:term label U):
 RadixDepthForest.bank ts=map RadixPositionTable.closed0 es->Forall(RadixPositionScan.full f)es->NoDup(RadixPositionTable.keys es)->
 exists d,RadixBackendWire.path pos table(checked w ts m r(rows es)z ends(spans es)(sources w ds)n k park)d d(stored w ts es ds m r z ends n k park) /\
 d<=(9*f+16)*length es+(11*w+20)*length ds+6.
Proof. intros F Width Fresh;set(wordlist:=@wordchain U w(RadixDepthForest.text ts));set(carry:=build RadixPositionPorts.Carry[wordlist;m;r;z;ends;sources w ds;n;k;park]);
 set(saved:=build RadixPositionPorts.Saved[db(RadixPositionTable.fill es RadixRAMTrie.Empty);rows es;spans es;flags es;wordlist;m;r;z;ends;n;k;park]).
 destruct(@zip_trace U f es carry Width Fresh)as[a[P Cp]];destruct(@map_trace U w ds saved)as[b[Q Cq]];
 exists(1+(a+(1+b)));split;[unfold checked;rewrite F,return_flags;eapply RadixBackendWire.step with(v:=1)(u:=zipper es RadixRAMTrie.Empty carry);[apply RadixBackendWire.firing;reflexivity|];eapply RadixBackendWire.link;[exact P|];eapply RadixBackendWire.step with(v:=1)(u:=map_start w ds saved);[apply RadixBackendWire.firing;reflexivity|exact Q]|lia]. Qed.
Print Assumptions directories.
