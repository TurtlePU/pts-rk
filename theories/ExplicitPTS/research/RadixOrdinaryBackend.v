From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals CompactScope CompactRecords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryFinalHost RadixOrdinaryIndex RadixOperandForest.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryNames RadixOrdinarySteps RadixOrdinaryDirectory RadixOrdinaryBudget RadixJointBounds RadixArgumentSites RadixArgumentWidths RadixPositionFlow.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition from_prep {U:Set}(g:graph RadixOrdinaryHost.label U):=place Prep g.
Lemma prep_trace {U:Set} g d v h:RadixBackendWire.path RadixOrdinaryHost.pos RadixOrdinaryHost.table g d v h->
 RadixBackendWire.path pos table(@from_prep U g)d v(from_prep h).
Proof. intro P;pose proof(@RadixOrdinaryLift.active _ _ _ _ Prep(@var label U)RadixOrdinaryHost.pos pos RadixOrdinaryHost.table table(fun _=>eq_refl)prep_active _ _ _ _ P)as Run;unfold graft in Run;now rewrite !graph_id in Run. Qed.
Definition retained {U:Set} w mode x lib(h bank o:term RadixOrdinaryHost.label U) v:=rename Prep(sub_term(fun _:unit=>RadixOrdinaryNames.hold w mode x lib h bank o)(rename RadixOrdinaryNames.calc v)).
Definition num {U:Set} w j:=rename Prep(@RadixOrdinarySteps.bytes U(digits w j)).
Definition parked {U:Set} w mode x(h bank o:term RadixOrdinaryHost.label U):=rename Prep(RadixOrdinaryHost.cc RadixOrdinaryHost.Saved[RadixOrdinarySteps.bytes(digits w(RadixOrdinaryForest.count x));RadixOrdinaryHost.cc(RadixOrdinaryHost.Hold mode)[RadixOrdinarySteps.src x;h;bank;o]]).
Definition sizes f ts:=map(fun z=>digits f(snd z+ClosedTarget.size(fst z)))(RadixCatalog.located 0 ts).
Definition output {U:Set} w mode x lib m rs rr(h bank o:term RadixOrdinaryHost.label U):=let f:=S(S w)in let ts:=RadixOrdinaryNames.trees lib x in let pack:=@retained U w mode x lib h bank o in
 stored w ts(RadixPositionTable.rows f rs ts)(RadixOrdinaryDirectory.links x lib)(pack(RadixSpanBank.store m))(vals rr)(pack(RadixSpanWalk.word(digits f 0)))(vals(sizes f ts))(num w(RadixOrdinaryForest.count x))(num w(RadixArgumentLayout.total(RadixOrdinaryBudget.roots lib x)))(parked w mode x h bank o).
Lemma positioned w x lib:forall U,rename Prep(@RadixOrdinarySteps.dir U w(RadixOrdinaryDirectory.links x lib))=sources w(RadixOrdinaryDirectory.links x lib).
Proof. intro U;unfold RadixOrdinarySteps.dir,sources;rewrite <-RadixPositionFlow.directory;unfold RadixPositionFlow.original;now rewrite !rename_twice. Qed.
Lemma keep_ids {U:Set} w mode x lib(h bank o:term RadixOrdinaryHost.label U) ids:retained w mode x lib h bank o(RadixSpanWalk.words ids)=vals ids.
Proof. unfold retained;rewrite RadixOrdinaryNames.tground;unfold RadixOrdinaryNames.target,vals;now rewrite rename_twice. Qed.
Lemma rg {U V:Set} es(f:U->term RadixOrdinaryHost.label V):sub_term f(rename RadixOrdinaryNames.calc(@RadixSpanWalk.ranges U es))=rename RadixOrdinaryNames.calc(RadixSpanWalk.ranges es).
Proof. induction es as[|[p q]es IH];[reflexivity|]. change(@node RadixOrdinaryHost.label V(RadixOrdinaryNames.calc(RadixSpanWalk.C RadixSpanWalk.Range))[sub_term f(rename RadixOrdinaryNames.calc(RadixSpanWalk.word p));sub_term f(rename RadixOrdinaryNames.calc(RadixSpanWalk.word q));sub_term f(rename RadixOrdinaryNames.calc(RadixSpanWalk.ranges es))]=@node RadixOrdinaryHost.label V(RadixOrdinaryNames.calc(RadixSpanWalk.C RadixSpanWalk.Range))[RadixOrdinaryNames.dest p;RadixOrdinaryNames.dest q;rename RadixOrdinaryNames.calc(RadixSpanWalk.ranges es)]);now rewrite !RadixOrdinaryNames.dground,IH. Qed.
Lemma keep_ranges {U:Set} w mode x lib(h bank o:term RadixOrdinaryHost.label U) es:retained w mode x lib h bank o(RadixSpanWalk.ranges es)=ranges es.
Proof. unfold retained;rewrite rg;unfold ranges;now rewrite rename_twice. Qed.
Lemma serial_words {U:Set} w ts:rename Prep(@RadixOrdinarySteps.data U w ts)=wordchain w ts.
Proof. unfold RadixOrdinarySteps.data,wordchain;now rewrite rename_twice. Qed.
Lemma spelling lib x:RadixDepthForest.text(RadixOrdinaryNames.trees lib x)=RadixArgumentLayout.text(RadixOrdinaryBudget.roots lib x).
Proof. apply RadixOrdinaryNames.spelled. Qed.
Lemma clean_words {U:Set} w b lib x:logical x=library_node lib->T.width_ok b(@drawing U x)->RadixArgumentLayout.legal_file lib->b<w->2<=w->
 Forall(fun z=>token_word z<2^(S(S w)))(RadixDepthForest.text(RadixOrdinaryNames.trees lib x)).
Proof. intros Eq Width Scope Gap Two;rewrite spelling;assert(Valid:Forall(RadixArgumentWidths.valid b)(RadixOrdinaryBudget.roots lib x)).
 { unfold RadixOrdinaryBudget.roots;apply RadixArgumentWidths.all_fit;[eapply RadixArgumentWidths.bounds_file;[exact Eq|exact Width|exact Scope]|constructor;[apply RadixOrdinaryForest.width;eapply RadixOperandTokenSafe.shape_width;[exact Width|lia]|constructor]]. }
 clear -Valid Gap Two;unfold RadixArgumentLayout.text;induction Valid as[|q qs Fit Tail IH];cbn[flat_map];[apply Forall_nil|apply Forall_app;split;[exact(@RadixJointBounds.argument_words w b q Gap Two Fit)|exact IH]]. Qed.
Lemma dir_size x lib:logical x=library_node lib->length(RadixOrdinaryDirectory.links x lib)<=2*RadixOrdinaryForest.count x.
Proof. intro Eq;unfold RadixOrdinaryDirectory.links,RadixOrdinaryDirectory.cover_rows;rewrite length_app,length_rev;
 pose proof(f_equal (@length nat)(RadixOrdinaryDirectory.owners x 0(RadixOrdinaryDirectory.offset lib)))as K;rewrite length_map,length_seq in K;
 pose proof(RadixArgumentSites.position_count lib);pose proof(f_equal nodes Eq)as N;change(RadixOrdinaryForest.count x=RadixArgumentLayout.lib_size lib)in N;lia. Qed.
Theorem connected {U:Set} w b mode x lib(h bank o:term RadixOrdinaryHost.label U):logical x=library_node lib->T.width_ok b(@drawing U x)->RadixArgumentLayout.legal_file lib->b<w->2<=w->2*RadixOrdinaryForest.count x<=2^w->
 let f:=S(S w)in let ts:=RadixOrdinaryNames.trees lib x in let sites:=RadixSpanBank.sites 0 ts in exists m rs rr ids d,
 RadixInternKeys.valid f m rs /\Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))sites)ids /\
 (forall i j t p u s a b,nth_error sites i=Some(t,p)->nth_error sites j=Some(u,s)->nth_error ids i=Some a->nth_error ids j=Some b->(a=b<->t=u)) /\
 RadixBackendWire.path pos table(from_prep(RadixOrdinaryFlow.input w mode(drawing x)h bank o))d d(output w mode x lib m rs rr h bank o) /\
 d<=4*agents(@drawing U x)+(53*w+2*b+282+90*f)*RadixOrdinaryForest.count x+7*w+2*f+51.
Proof. intros Eq Width Scope Gap Two Cap f ts sites;destruct(@RadixOrdinaryNames.ordinary_classes U w b mode x lib h bank o Eq Width Scope Gap Two Cap)as(m&rs&rr&ids&a&Good&Roots&Align&Exact&Init&Ci);
 set(es:=RadixPositionTable.rows f rs ts);set(ds:=RadixOrdinaryDirectory.links x lib);set(pack:=@retained U w mode x lib h bank o);
 set(n:=RadixOrdinaryForest.count x);set(toks:=RadixArgumentLayout.total(RadixOrdinaryBudget.roots lib x));set(z:=pack(RadixSpanWalk.word(digits f 0)));set(endlist:=vals(sizes f ts):term label U);set(park:=parked w mode x h bank o).
 pose proof(@prep_trace U _ _ _ _ Init)as Run.
 change(RadixBackendWire.path pos table(from_prep(RadixOrdinaryFlow.input w mode(drawing x)h bank o))a a
 (equation(node(joint(RadixJointNameHost.Calc(RadixSpanWalk.C RadixSpanWalk.Located)))[pack(RadixSpanBank.store m);pack(RadixSpanWalk.words rr);pack(RadixSpanWalk.words ids);z;pack(RadixSpanWalk.words(sizes f ts));pack(RadixSpanWalk.ranges(map(RadixSpanBank.interval_at f)sites))])
 (node(joint(RadixJointNameHost.C RadixJointNameHost.Saved))[rename Prep(RadixOrdinarySteps.data w(RadixArgumentLayout.text(RadixOrdinaryBudget.roots lib x)));rename Prep(RadixOrdinarySteps.dir w(rev(RadixArgumentLayout.directory(RadixOrdinaryBudget.roots lib x)0)));num w n;num w toks;park])))in Run;
 unfold pack at 2 3 4 5 in Run;rewrite !keep_ids,keep_ranges,serial_words,RadixOrdinaryDirectory.encoded_directory,positioned,<-spelling in Run;fold ts ds endlist in Run.
 destruct(@depth_check U w ts(pack(RadixSpanBank.store m))(vals rr)(vals ids)z endlist(ranges(map(RadixSpanBank.interval_at f)sites))(sources w ds)(num w n)(num w toks)park Two(@clean_words U w b lib x Eq Width Scope Gap Two))as[e[Depth Ce]].
 destruct(@RadixPositionFlow.aligned f m rs ts ids Good Align)as[Ei[Es[Ez Full]]];fold es in Ei,Es,Ez,Full;fold sites in Es;
 set(total:=length(RadixDepthForest.text ts));assert(Size:S total<=2*n)by(unfold total,ts;rewrite spelling,RadixArgumentLayout.text_length;apply RadixOrdinaryBudget.capacity,Eq).
 assert(Cf:total<2^f)by(unfold f;cbn[Nat.pow];lia).
 destruct(@directories U w f ts es ds(pack(RadixSpanBank.store m))(vals rr)z endlist(num w n)(num w toks)park Ez Full(@RadixPositionTable.sites_distinct f rs ts Cf))as[k[Finish Ck]];
 rewrite Ei,Es,name_words,bounds_rows in Depth;rewrite Ei,Es,name_words,bounds_rows in Run;
 exists m,rs,rr,ids,(a+(e+k));split;[exact Good|];split;[exact Roots|];split;[exact Align|];split;[exact Exact|];split;[eapply RadixBackendWire.link;[exact Run|];eapply RadixBackendWire.link;[exact Depth|exact Finish]|].
 assert(Card:length es=total)by(unfold es,RadixPositionTable.rows,total;rewrite length_map;apply RadixPositionTable.token_count).
 pose proof(@dir_size x lib Eq)as Dir;fold ds n in Dir,Ci;fold f in Ci;fold total in Ce;rewrite Card in Ck;nia. Qed.
Print Assumptions connected.
