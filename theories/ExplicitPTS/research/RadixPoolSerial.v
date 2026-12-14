From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetBitVerdict NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative NetFrontPorts.
From PTSrk.ExplicitPTS.research Require Import RadixPoolWidth.
From PTSrk.ExplicitPTS.research Require RadixPoolRaw RadixOperandWidth RadixFront RadixBackendRecord RadixBackendRows RadixBackendScope RadixBackendFrame RadixBackendStream.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive host:Set:=Core(s:label)|Word(s:NetWords.control)|Reader(s:NetBits.state)|Failure|Start.
Definition scope s:=data(RadixBackendRelocate.Old(RadixBackendSyntax.Old s)).
Definition value:=scope(RadixBackendScope.Old(RadixBackendFrame.orig RadixBackendRecord.Ready)).
Definition dat h:=Core(data(RadixBackendRelocate.hd h)).
Definition gates:=[scope(RadixBackendScope.Old(RadixBackendFrame.orig RadixBackendRecord.Check));
 scope(RadixBackendScope.nrow RadixBackendRows.Next);scope(RadixBackendScope.Old(RadixBackendFrame.New(RadixBackendFrame.Open(RadixBackendScope.root_kind false))));
 scope(RadixBackendScope.New RadixBackendScope.Open);data(RadixBackendRelocate.Old(RadixBackendSyntax.New RadixBackendSyntax.Open));data(RadixBackendRelocate.New(RadixBackendRelocate.Open false));RadixPoolWidth.C RadixOperandWidth.Begin].
Definition source x:=match x with
 |Old(RadixPoolHost.K(RadixPositionPorts.Old(RadixDepthHost.Base(RadixJointNameHost.Input(RadixArgumentHost.Core
   (RadixOperandTokenHost.Core(RadixOperandShare.Old(RadixOperandInstall.Old(RadixBackendRelocate.Old(RadixBackendSyntax.Old s))))))))))=>Some s|_=>None end.
Definition head_at x:=match source x with Some s=>RadixBackendScope.read_head s|None=>None end.
Definition ready_at x:=match source x with Some s=>RadixBackendScope.split_ready s|None=>false end.
Lemma known_source x s:source x=Some s->scope s=x.
Proof. destruct x as[x|x];try discriminate;destruct x as[x|x|x];try discriminate;destruct x as[x|x|x];try discriminate;destruct x as[x|x|];try discriminate;
 destruct x as[x|x|x];try discriminate;destruct x as[x|x|x|x|x];try discriminate;destruct x as[x|x|x|x|x];try discriminate;
 destruct x as[x|x|x];try discriminate;destruct x as[x|x];try discriminate;destruct x as[x|x];try discriminate;destruct x as[x|x];try discriminate;intro E;now injection E as <-. Qed.
Definition positive s:=match s with Core k=>pos k|Failure=>true|_=>false end.
Definition arity s:=match s with Core k=>aux k|Word k=>S(NetWords.aux k)|Reader k=>S(NetBits.argc k)|Failure=>0|Start=>1 end.
Definition launcher {A:Set}(t o:term host A):=equation(node(Core value)[t])(RadixBackendStream.push(map Core gates)o).
Definition rules c p n:=match n,p with
 |Core y,Core x=>option_map(place Core)(table x y)
 |Word k,Core x=>match head_at x with Some h=>wrow dat Word(Core value)h k|_=>None end
 |Reader k,Core x=>match head_at x with Some h=>brow dat Word Reader(Core value)Failure c h k|_=>None end
 |Start,Core x=>if ready_at x then Some(launcher(var 0)(var 1))else None
 |Start,Failure=>Some(equation(node(dat E)[])(var 0))|_,_=>None end.
Definition input c bs:=RadixFront.input dat Word Reader(Core value)Failure Start c bs.
Definition lit {A:Set} t:=@datum label(fun h=>data(RadixBackendRelocate.hd h)) A(fun _=>node(data(RadixBackendRelocate.hd E))[])t.
Lemma literal_relabel t:@rename _ _ data unit(RadixBackendRelocate.source t)=lit t.
Proof. unfold RadixBackendRelocate.source,lit;induction t;cbn [datum rename map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma installed t:RadixPoolRaw.raw false t=equation(node value[lit t])(RadixBackendStream.push gates(var tt)).
Proof. unfold RadixPoolRaw.raw,RadixBackendRelocate.bank,RadixBackendSyntax.bank,RadixBackendScope.bank.
 cbn [graft place rename sub_graph sub_term map];rewrite RadixBackendSyntax.source_sub,RadixBackendRelocate.rehome_source,RadixPoolRaw.same_bank;rewrite rename_twice;change(fun s=>Old(RadixPoolRaw.pooldata s))with data;rewrite literal_relabel;reflexivity. Qed.
Lemma known_data x h:head_at x=Some h->Core x=dat h.
Proof. unfold head_at;destruct(source x)as[s|]eqn:E;try discriminate;intro F;rewrite <-(known_source _ E),(RadixBackendScope.known_data s F);reflexivity. Qed.
Lemma known_ready x:ready_at x=true->x=value.
Proof. unfold ready_at;destruct(source x)as[s|]eqn:E;try discriminate;intro F;rewrite <-(known_source _ E),(@RadixBackendScope.known_ready s F);reflexivity. Qed.
Theorem signature c:rules_well_formed positive arity(rules c)(12+c).
Proof.
 intros[p|p|p| |][n|n|n| |]g E0;try discriminate.
 - cbn [rules]in E0;destruct(table p n)as[z|]eqn:V;try discriminate;injection E0 as <-;
   destruct(@embedded _ _ Core pos positive aux arity table 12 p n z(fun _=>eq_refl)(fun _=>eq_refl)RadixPoolWidth.signature V)as[L[R[G[T0[A M]]]]];repeat split;auto;lia.
 - cbn[rules]in E0;destruct(head_at p)as[h|]eqn:H0;try discriminate;rewrite(known_data p H0).
   destruct(@valid_word host dat Word(Core value)Failure arity(fun _=>eq_refl)(fun _=>ltac:(cbn;lia))eq_refl eq_refl h n g E0)as[V[G[A M]]];repeat split;auto;lia.
 - cbn[rules]in E0;destruct(head_at p)as[h|]eqn:H0;try discriminate;rewrite(known_data p H0).
   destruct(@valid_bit host dat Word Reader(Core value)Failure arity(fun _=>eq_refl)(fun _=>ltac:(cbn;lia))(fun _=>ltac:(cbn;lia))eq_refl eq_refl c h n g E0)as[V[G[A M]]];repeat split;auto;lia.
 - cbn[rules]in E0;destruct(ready_at p)eqn:H0;try discriminate;rewrite(known_ready p H0);injection E0 as <-;repeat split;try reflexivity;cbn;lia.
 - injection E0 as <-;repeat split;try reflexivity;cbn;lia.
Qed.
Lemma rename_lit t:NetWords.wires t=[]->@rename _ _ Core unit(lit t)=RadixFront.literal dat t.
Proof. unfold lit,RadixFront.literal;induction t;intro Is;cbn [NetWords.wires]in Is;try discriminate;
 repeat match goal with H:_++_=[]|-_=>apply app_eq_nil in H as[? ?]end;cbn [datum rename map];rewrite ?IHt,?IHt1,?IHt2,?IHt3 by assumption;reflexivity. Qed.
Lemma lift_run c g h d v:RadixBackendWire.path pos table g d v h->RAMPortTrace.path positive(rules c)(@place _ _ Core unit g)d v(place Core h).
Proof. intro P;apply RadixBackendWire.physical in P;induction P as[g|g mid v n w h Step Path IH].
 - apply RAMPortTrace.idle.
 - eapply RAMPortTrace.step;[|exact IH];eapply(disjoint_round Core pos positive table(rules c));try exact Step;intros;reflexivity.
Qed.
Definition outcome w ws g:=exists bank out,g=place Core out /\ RadixPoolRaw.located w ws bank out /\
 NetWords.regular(Nat.log2_up(length ws))bank /\NetWords.words bank=map stream ws++repeat Blank(2^Nat.log2_up(length ws)-length ws).
Theorem serial c ws:0<c->Forall(fun x:list bool=>length x=NetBits.width c(length ws))ws->
 exists g d,RAMPortTrace.path positive(rules c)(input c(concat ws))d d g /\outcome(NetBits.width c(length ws))ws g /\
 d<=(13*1800+3000*c)*(length(concat ws)+1).
Proof.
 intros C0 Width;destruct(serial_bit_bank c ws C0 Width)as[r[t[Front[Rg[E Bnd]]]]].
 set(q:=length ws)in *;set(w:=NetBits.width c q)in *;assert(Q:q<2^w).
 { pose proof(ex_bound q)as[_ U];unfold w,NetBits.width;assert(exponent q<=c*exponent q)by nia.
   eapply Nat.lt_le_trans;[|apply Nat.pow_le_mono_r;[lia|eassumption]];lia. }
 destruct(@RadixPoolRaw.compact w ws t Q Width Rg E)as[g[d[Run[Out Charge]]]];fold q in Charge.
 assert(Good:Forall RadixBackendRecord.legal_leaf(NetWords.words t)).
 { rewrite E;apply Forall_app;split;[apply Forall_map,Forall_forall;intros y _;right;eauto|apply Forall_forall;intros y H;apply repeat_spec in H;now left]. }
 assert(Launch:RAMPortTrace.path positive(rules c)(RadixFront.state dat Word Reader(Core value)Failure Start(Pack(Answer t)))1 1(place Core(RadixPoolRaw.raw false t))).
 { rewrite installed;apply RAMPortTrace.one,firing;unfold RadixFront.state,RadixFront.entry;cbn [bit_frame word_frame body map List.app place rename].
   rewrite rename_lit by(eapply RadixBackendRecord.no_wires;eassumption);reflexivity. }
 exists(place Core g),(r+(1+d));split.
 - eapply RAMPortTrace.link;[|eapply RAMPortTrace.link;[exact Launch|apply lift_run,Run]].
   eapply(@RadixFront.prefix_path host dat Word Reader(Core value)Failure Start positive(rules c)c arity);try reflexivity;exact Front.
 - split;[exists t,g;auto|].
   pose proof(length_uniform _ ws Width)as Len;fold q w in Len.
   assert(Wpos:0<w)by(unfold w,NetBits.width;pose proof(exponent_pos q);nia).
   set(n:=length(concat ws))in *;assert(D0:d<=1800*(q+1)*(w+5))by exact Charge.
   destruct q as[|q0]eqn:N.
   + assert(H0:w=c)by(unfold w,NetBits.width,exponent;change(c*1=c);lia).
     change(n=0*w)in Len. rewrite Nat.mul_0_l in Len. clear -D0 Len Bnd H0;rewrite Len in Bnd|-*;rewrite H0 in D0;cbn [Nat.add]in D0;rewrite ?Nat.mul_1_r in Bnd|-*;nia.
   + assert(SQ:S q0<=n)by nia;assert(SW:w<=n)by nia;clear -D0 Len Bnd SQ SW;nia.
Qed.
Definition project x:=match x with Core s=>head_at s|_=>None end.
Theorem impossible_length c bs:0<c->(forall q,length bs<>Serial.bits c q)->exists d,
 RAMPortTrace.path positive(rules c)(input c bs)d d(RadixFront.result dat []) /\
 RadixFront.observe project(RadixFront.result dat [])=Some [] /\d<=(31+4*c)*(length bs+2).
Proof. exact(@RadixFront.impossible_length host dat Word Reader(Core value)Failure Start positive(rules c)c arity eq_refl eq_refl
 (fun _=>eq_refl)(fun _=>eq_refl)(fun _=>eq_refl)(fun _ _=>eq_refl)(fun _ _=>eq_refl)eq_refl eq_refl eq_refl project(fun _=>eq_refl)bs). Qed.
(** Every raw stream either fails the length test on the wire or reaches
    the checked compact-bank outcome, including failure of framing or scope. *)
Theorem raw c bs : 0<c -> exists g d,
 RAMPortTrace.path positive(rules c)(input c bs)d d g /\
 ((exists ws,concat ws=bs /\ Forall(fun x:list bool=>length x=NetBits.width c(length ws))ws /\ outcome(NetBits.width c(length ws))ws g) \/
  ((forall q,length bs<>Serial.bits c q) /\ g=RadixFront.result dat [])) /\
 d<=(13*1800+3000*c)*(length bs+2).
Proof.
 intro C0;destruct(bracket c(length bs)C0)as[q[L U]].
 destruct(Nat.eq_dec(length bs)(Serial.bits c q))as[E|N].
 - set(ws:=chunks q(NetBits.width c q)bs).
   destruct(@chunk_spec q(NetBits.width c q)bs E)as[Back[Count Width]];fold ws in Back,Count,Width.
   assert(F:Forall(fun x:list bool=>length x=NetBits.width c(length ws))ws)by now rewrite Count.
   destruct(@serial c ws C0 F)as[g[d[P[O B]]]];rewrite Back in P,B;exists g,d;split;[exact P|split;[left;eauto|nia]].
 - assert(No:forall j,length bs<>Serial.bits c j).
   { intro j;destruct(Nat.le_gt_cases j q);[pose proof(NetBitVerdict.monotone_bits c j q H)|pose proof(NetBitVerdict.monotone_bits c(S q)j H)];lia. }
   destruct(@impossible_length c bs C0 No)as[d[P[_ B]]];exists(RadixFront.result dat []),d;split;[exact P|split;[right;auto|nia]].
Qed.
Print Assumptions raw.
Print Assumptions serial.
Print Assumptions impossible_length.
Print Assumptions signature.
