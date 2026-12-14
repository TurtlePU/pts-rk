From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector RecordCodec Framing CompactScope CompactRecords RAMInput RAMCode RAMScope TreeEncoding RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortData.
From PTSrk.ExplicitPTS.research Require Import RadixRAMTreeWidth.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryRawBackend RadixOrdinaryRawHost RadixOrdinaryFinalHost RadixOrdinaryHost RadixOrdinarySteps RadixOrdinaryFlow RadixOrdinaryForest RadixOrdinaryBackend RadixOrdinaryBudget RadixOrdinaryNames RadixOrdinaryLookup RadixOrdinaryRecords RadixOrdinaryLift RadixPoolRaw RadixPoolWidth RadixPoolHost RadixPoolMerge RadixRAMTreeBoolean RadixRAMPreparedFacts RadixRAMBuild RadixBackendWire RadixBackendRelocate RadixOperandForest RadixOperandShare RadixInternKeys RadixSpanBank RadixArgumentLayout.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma pool_rows p n g:RadixBackendRelocate.table p n=Some g->RadixPoolHost.table(RadixPoolRaw.pooldata p)(RadixPoolRaw.pooldata n)=Some(place RadixPoolRaw.pooldata g).
Proof.
 intro A;assert(I0:RadixOperandInstall.table(RadixOperandInstall.Old p)(RadixOperandInstall.Old n)=Some(place RadixOperandInstall.Old g))by(change(option_map(place RadixOperandInstall.Old)(RadixBackendRelocate.table p n)=Some(place RadixOperandInstall.Old g));now rewrite A).
 assert(Q:RadixOperandTokenHost.Q.table(RadixOperandTokenHost.Q.data p)(RadixOperandTokenHost.Q.data n)=Some(place RadixOperandTokenHost.Q.data g)).
 { unfold RadixOperandTokenHost.Q.data;rewrite RadixOperandTokenHost.Q.embedded_old,I0;cbn [option_map];now rewrite place_twice. }
 pose proof(RadixOperandTokenHost.core_hit _ _ Q)as H0;unfold RadixOperandTokenFlow.data;rewrite place_twice in H0.
 pose proof(RadixArgumentHost.core_hit _ _ H0)as H1;rewrite place_twice in H1.
 pose proof(RadixJointNameHost.input_hit _ _ H1)as H2;rewrite place_twice in H2.
 pose proof(RadixDepthHost.input_hit _ _ H2)as H3;rewrite place_twice in H3.
 pose proof(RadixPositionPorts.front_hit _ _ H3)as H4;rewrite place_twice in H4.
 unfold RadixPoolRaw.pooldata,RadixPoolHost.fromA,RadixOperandTokenFlow.data;rewrite RadixPoolHost.front,H4;cbn[option_map];now rewrite !place_twice. Qed.
Lemma source_rules p n g:RadixBackendRelocate.table p n=Some g->table(data p)(data n)=Some(place data g).
Proof. intro X;pose proof(@pool_rows p n g X)as C;assert(H:RadixOrdinaryHost.table(RadixOrdinaryHost.K(RadixPoolRaw.pooldata p))(RadixOrdinaryHost.K(RadixPoolRaw.pooldata n))=Some(place RadixOrdinaryHost.K(place RadixPoolRaw.pooldata g)))by(change(option_map(place RadixOrdinaryHost.K)(RadixPoolHost.table(RadixPoolRaw.pooldata p)(RadixPoolRaw.pooldata n))=Some(place RadixOrdinaryHost.K(place RadixPoolRaw.pooldata g)));now rewrite C).
 pose proof(@RadixOrdinaryFinalHost.prep_active _ _ _ H)as Z;pose proof(@RadixOrdinaryRawHost.before_hit _ _ _ Z)as Hit;change(option_map(place Old)(RadixOrdinaryRawHost.table(RadixOrdinaryRawHost.before(RadixOrdinaryFinalHost.Prep(RadixOrdinaryHost.K(RadixPoolRaw.pooldata p))))(RadixOrdinaryRawHost.before(RadixOrdinaryFinalHost.Prep(RadixOrdinaryHost.K(RadixPoolRaw.pooldata n)))))=Some(place data g));rewrite Hit;cbn[option_map];now rewrite !place_twice. Qed.
(** The compact controller may retain all its source-address directories
    behind the ordinary comparison outlet. The only width field consumed by
    this handoff is already present in the live syntax. *)
Theorem launch {U:Set} mode a w(h bank o:term RadixOrdinaryHost.label U):
 RadixBackendSyntax.width_ok w(@RadixOperandForest.drawing U a)->
 RadixBackendWire.path pos table
   (initial mode(RadixOperandForest.drawing a)(rename prep h)(rename prep bank)(rename prep o))
   (1+(1+((1+2*w)+1)))(1+(1+((1+2*w)+1)))
   (place Old(RadixOrdinaryRawBackend.begin_(S(S(S w)))mode a h bank o)).
Proof.
 intro Fit;pose proof(@width U mode(RadixOperandForest.drawing a)(RadixOperandForest.logical a)w(rename prep h)(rename prep bank)(rename prep o)(RadixOperandForest.layout a)Fit)as Go.
 unfold RadixOrdinaryRawBackend.begin_,RadixOrdinaryBackend.from_prep,RadixOrdinaryFlow.input,RadixOrdinaryHost.a,RadixOrdinaryHost.cc,parsed,field,from_syntax,RadixOrdinarySteps.syntax,RadixOrdinarySteps.bytes in *;cbn[place rename map]in *;rewrite !rename_twice in *;exact Go.
Qed.
Definition raw mode(t:NetWords.tree):=graft data(fun _:unit=>c RadixOperandWidth.Begin[var tt])(@RadixBackendRelocate.bank unit mode t(var tt)).
Definition reject:=@equation label unit(node e[])(var tt).
Definition body x:=RadixOrdinaryHost.K(RadixPoolRaw.pooldata x).
Definition marks n:=rename body(@RadixBackendRelocate.marks unit n).
Definition input_bank t:=rename body(@RadixBackendRelocate.source unit t).
Lemma same_marks {A D:Set}(f:A->term label D)n:sub_term f(rename data(@RadixBackendRelocate.marks A n))=rename prep(rename body(@RadixBackendRelocate.marks D n)).
Proof. induction n;[reflexivity|change(node(data(RadixBackendRelocate.New RadixBackendRelocate.Tick))[sub_term f(rename data(RadixBackendRelocate.marks n))]=node(data(RadixBackendRelocate.New RadixBackendRelocate.Tick))[rename prep(rename body(RadixBackendRelocate.marks n))]);now rewrite IHn]. Qed.
Lemma same_bank {A D:Set}(f:A->term label D)t:sub_term f(rename data(@RadixBackendRelocate.source A t))=rename prep(rename body(@RadixBackendRelocate.source D t)).
Proof. unfold RadixBackendRelocate.source;induction t;cbn[datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Definition begin_ w mode x n t:=place Old(RadixOrdinaryRawBackend.begin_ w mode x(marks n)(input_bank t)(var tt)).
Definition started w mode ws t(g:graph label unit):=if RadixBackendScope.accepted mode ws then exists x a n,
 RadixBackendRelocate.extracted mode(records(map NetAdd.number ws))x n /\RadixOperandForest.logical a=x /\RadixBackendSyntax.width_ok w(@RadixOperandForest.drawing unit a) /\g=begin_(S(S(S w)))mode a n t else g=reject.
Theorem width_stage mode w ws t:let q:=length ws in let h:=Nat.log2_up q in q<2^w->Forall(fun x:list bool=>length x=w)ws->regular h t->NetWords.words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,RadixBackendWire.path pos table(raw mode t)d d g /\started w mode ws t g /\d<=667*(q+1)*(w+1)+2*w+4.
Proof. intros q h Q Width Rg E;destruct(@RadixBackendRelocate.connected_relocation_width unit mode w ws t(var tt)Q Width Rg E)as[g[d[Run[Out D0]]]];fold q in D0.
 pose proof(@RadixOrdinaryLift.active _ _ unit unit data(fun _:unit=>c RadixOperandWidth.Begin[var tt])RadixBackendRelocate.pos pos RadixBackendRelocate.table table(fun _=>eq_refl)source_rules _ _ _ _ Run)as Parser;
 fold(raw mode t)in Parser;unfold RadixBackendRelocate.width_outcome in Out;unfold started;destruct(RadixBackendScope.accepted mode ws)eqn:OK.
 - destruct Out as[x[pt[n[Ex[Rep[Fit ->]]]]]];destruct(@RadixOperandForest.complete _ _ _ Rep)as[a[Pt Logic]].
   change(RadixBackendWire.path pos table(raw mode t)d d(equation(node(ready mode)[sub_term(fun _:unit=>c RadixOperandWidth.Begin[var tt])(rename data(rename RadixBackendRelocate.Old pt));sub_term(fun _:unit=>c RadixOperandWidth.Begin[var tt])(rename data(RadixBackendRelocate.marks n));sub_term(fun _:unit=>c RadixOperandWidth.Begin[var tt])(rename data(RadixBackendRelocate.source t))])(c RadixOperandWidth.Begin[var tt])))in Parser.
   rewrite rename_twice,same_marks,same_bank in Parser;
   assert(Syn:sub_term(fun _:unit=>c RadixOperandWidth.Begin[var tt])(rename(fun x=>data(RadixBackendRelocate.Old x))pt)=rename from_syntax pt)by(rewrite Pt;apply RadixOperandShare.ground).
   rewrite Syn in Parser;change(RadixBackendWire.path pos table(raw mode t)d d(initial mode pt(rename prep(marks n))(rename prep(input_bank t))(var tt)))in Parser.
   pose proof(@width unit mode pt x w(rename prep(marks n))(rename prep(input_bank t))(var tt)Rep Fit)as Init.
   assert(End:parsed mode pt(rename prep(marks n))(rename prep(input_bank t))(var tt)(S(S(S w)))=begin_(S(S(S w)))mode a n t).
   { rewrite Pt;unfold begin_,RadixOrdinaryRawBackend.begin_,RadixOrdinaryBackend.from_prep,RadixOrdinaryFlow.input,RadixOrdinaryHost.a,RadixOrdinaryHost.cc,parsed,field,from_syntax,RadixOrdinarySteps.syntax,RadixOrdinarySteps.bytes;cbn[place rename map];rewrite !rename_twice;reflexivity. }
   rewrite End in Init;exists(begin_(S(S(S w)))mode a n t),(d+(1+(1+((1+2*w)+1))));split;[eapply RadixBackendWire.link;[exact Parser|exact Init]|split;[exists x,a,n;split;[exact Ex|split;[symmetry;exact Logic|split;[now rewrite <-Pt|reflexivity]]]|lia]].
 - subst g;exists reject,(d+1);split;[eapply RadixBackendWire.link;[exact Parser|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]|split;[reflexivity|lia]]. Qed.
Lemma length_nodes ws cl:RAMScope.decode(records(map NetAdd.number ws))=Some cl->nodes(TreeEncoding.scratch(local_claim cl))<=length ws.
Proof. intro Dec;destruct(proj1(RAMScope.decode_exact _ _)Dec)as[_ Tags];pose proof(f_equal (@length(option tag)) Tags)as N;rewrite length_map,spelled_length in N;rewrite TreeEncoding.scratch_size,TreeEncoding.claim_is_local;pose proof(RadixBackendRelocate.word_bound ws);cbn[length]in N;lia. Qed.
Lemma legal cl:RadixArgumentLayout.legal_file(RadixRAMPreparedFacts.generated_file cl).
Proof. destruct cl as[k G e T];split;[apply (@RadixArgumentLayout.scoped_legal _ 0 0);eapply(@TreeEncoding.scope_nested (local_decls G) k G eq_refl (local_code e));apply TreeEncoding.scope_local|exact I]. Qed.
Definition ordinary w ws t(g:graph label unit):=if RadixBackendScope.accepted true ws then exists cl a m rs rr ids db next,let f:=RadixRAMPreparedFacts.generated_file cl in let k:=S(S(S w))in let field:=S(S k)in let ts:=RadixOrdinaryNames.trees f a in let n:=length(TreeEncoding.forward(RAMCode.declarations(local_claim cl))) in
 RAMScope.decode(records(map NetAdd.number ws))=Some cl/\RadixOperandForest.logical a=library_node f/\RadixBackendSyntax.width_ok w(@RadixOperandForest.drawing unit a)/\RadixInternKeys.valid field m rs/\Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode field)ts)rr/\RadixOrdinaryLookup.faithful ts field rs ids/\RadixOrdinaryLookup.exact_names ts ids/\RadixRAMBuild.registered field(RadixOrdinaryRecords.bank field ts)db/\length next=field/\NetAdd.number next=length(RadixOrdinaryRecords.bank field ts)/\g=place Old(RadixOrdinaryRawBackend.result k true a f m rs rr(marks n)(input_bank t)(var tt)db next)else g=reject.
Theorem prepared w ws t:let q:=length ws in let h:=Nat.log2_up q in q<2^w->Forall(fun x:list bool=>length x=w)ws->regular h t->NetWords.words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,RadixBackendWire.path pos table(raw true t)d d g/\ordinary w ws t g/\d<=2200*(q+1)*(w+6).
Proof. intros q h Q Width Rg E;destruct(@width_stage true w ws t Q Width Rg E)as[g[d[Run[Outcome C0]]]];unfold started in Outcome;unfold ordinary;destruct(RadixBackendScope.accepted true ws)eqn:Sc.
 - destruct Outcome as[x[a[n[[cl[Dec[-> ->]]][Logic[Fit ->]]]]]];set(f:=RadixRAMPreparedFacts.generated_file cl);set(k:=S(S(S w)));set(n:=length(TreeEncoding.forward(RAMCode.declarations(local_claim cl))));
 assert(L:RadixOperandForest.logical a=library_node f)by(exact Logic);assert(Count:RadixOrdinaryForest.count a<=q)by(unfold RadixOrdinaryForest.count;pose proof(f_equal nodes Logic)as NL;pose proof(@length_nodes ws cl Dec)as CL;unfold q;lia);assert(Cap:2*RadixOrdinaryForest.count a<=2^k)by(unfold k;cbn[Nat.pow];lia).
 destruct(@RadixOrdinaryRawBackend.connected unit k w true a f (marks n)(input_bank t)(var tt)L Fit(legal cl)ltac:(unfold k;lia)ltac:(unfold k;lia)Cap)as(m&rs&rr&ids&db&next&i&Good&Roots&Align&Exact&Reg&Len&Val&Trace&Spend).
 pose proof(@RadixBackendWire.transferred _ _ _ _ Old (@var label unit)RadixOrdinaryRawHost.pos pos RadixOrdinaryRawHost.table table(fun _=>eq_refl)inherited _ _ _ _ Trace)as G0;unfold graft in G0;rewrite !graph_id in G0.
 exists(place Old(RadixOrdinaryRawBackend.result k true a f m rs rr(marks n)(input_bank t)(var tt)db next)),(d+i);split;[eapply RadixBackendWire.link;[exact Run|exact G0]|split;[exists cl,a,m,rs,rr,ids,db,next;repeat first[assumption|split;[assumption|]];reflexivity|]].
 pose proof(@RadixBackendSyntax.storage_exact unit _ _ (@RadixOperandForest.layout unit a) w Fit)as Storage;change(agents(@RadixOperandForest.drawing unit a)=(w+2)*RadixOrdinaryForest.count a)in Storage;rewrite Storage in Spend;unfold k in Spend;fold q in C0;nia.
 - exists g,d;split;[exact Run|split;[exact Outcome|nia]]. Qed.
Print Assumptions launch.
Print Assumptions prepared.
