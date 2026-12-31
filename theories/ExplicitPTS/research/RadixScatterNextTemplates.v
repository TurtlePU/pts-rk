From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetBits RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixScatterNextShared RadixScatterNextLinearTrace RadixPorts RadixRankPorts RadixAdjacentPorts RadixLevelHost RadixLevelRank RadixLevelDriver RadixDriveRules RadixGatherDirectoryPorts RadixGatherDirectoryHost RadixLevelGather RadixReplyController RadixReplyValues RadixReplyPorts RadixReplyMachine RadixGatherPairHost RadixInstalledRank RadixInstalledKeys RadixScatterNextPieceProgram RadixScatterNextCatalogPlan.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module S:=RadixScatterNextShared.
Inductive skip:Set:=Zero|One|Two|Three|Four|Five|Six.
Definition down s:=match s with Six=>Five|Five=>Four|Four=>Three|Three=>Two|Two=>One|One|Zero=>Zero end.
Definition value s:=match s with Six=>6|Five=>5|Four=>4|Three=>3|Two=>2|One=>1|Zero=>0 end.
Inductive cmd:Set:=Width|Coord(s:skip)|Address|Home|Ready.
Inductive symbol:Set:=Old(s:S.symbol)|Ctl(c:cmd).
Definition native s:=Old(S.Core(S.K.Core s)).
Definition sort s:=native(RadixLevelHost.sort s).
Definition positive s:=match s with Old a=>S.positive a|Ctl Ready=>true|_=>false end.
Definition arity s:=match s with Old a=>S.arity a|Ctl Width|Ctl(Coord _)|Ctl Address=>7|Ctl Home=>8|Ctl Ready=>2 end.
Definition bus {A:Set} c(ws:list(term symbol A)):=node(Ctl c)ws.
Definition z {A:Set}:term symbol A:=node(sort RadixPorts.EndKey)[].
Definition bit {A:Set}(x:term symbol A):=node(sort(RadixPorts.Digit false))[x].
Definition op {A:Set} p(x:term symbol A):=node(native(RadixLevelHost.Lookup(RadixReplyPorts.Op p)))[x].
Definition endop {A:Set}:term symbol A:=node(native(RadixLevelHost.Lookup RadixReplyPorts.End))[].
Definition datum {A:Set}:term symbol A->term symbol A:=op RadixReplyMachine.Datum.
Definition addr {A:Set}:term symbol A->term symbol A:=op RadixReplyMachine.Address.
Definition templ {A:Set} (sa co home key keys rank:term symbol A):=node(native(RadixLevelHost.BuildDir RadixGatherDirectoryPorts.Template))
 [node(native(RadixLevelHost.Drive RadixDriveRules.Head))[sa;co;home];key;keys;rank].
Definition v:=@var symbol nat.
Definition tick (x:symbol):option bool:=match x with
 |Old(S.Core(S.K.Core(RadixLevelHost.Adj(RadixAdjacentPorts.R(RadixRankPorts.Bit _)))))=>Some true
 |Old(S.Core(S.K.Core(RadixLevelHost.Adj(RadixAdjacentPorts.R RadixRankPorts.End))))=>Some false|_=>None end.
Definition extra (tick:bool)(c:cmd):option(graph symbol nat):=
 let c2 x:=bit(bit x)in let c4 x:=c2(c2 x)in
 match tick,c with
 |true,Width=>Some(equation(v 0)(bus Width[datum(v 1);c2(v 2);c2(v 3);bit(v 4);v 5;v 6;v 7]))
 |false,Width=>Some(equation(v 4)(bus(Coord Six)[v 0;v 1;v 2;v 3;z;v 5;v 6]))
 |true,Coord s=>let gs:=match s with Zero=>[datum(datum(v 1));c4(v 2);c4(v 3);c2(v 4)]|_=>[v 1;v 2;v 3;v 4]end in
     Some(equation(v 0)(bus(Coord(down s))(gs++[bit(v 5);v 6;v 7])))
 |false,Coord _=>Some(equation(v 4)(bus Address[c2 z;addr(addr(v 0));v 1;v 2;v 3;v 5;v 6]))
 |true,Address=>Some(equation(v 0)(bus Address[c2(v 1);addr(addr(v 2));v 3;v 4;v 5;v 6;v 7]))
 |false,Address=>Some(equation(v 5)(bus Home[z;bit z;v 0;v 1;v 2;v 3;v 4;v 6]))
 |true,Home=>Some(equation(v 0)(bus Home[bit(v 1);bit(v 2);v 3;v 4;v 5;v 6;v 7;v 8]))
 |false,Home=>Some(equation(bus Ready[v 0;templ(v 2)(v 3)(v 1)(v 4)(v 5)(v 6)])(v 7))
 |_,_=>None end.
Definition table x y:=match y with Old b=>match x with Old a=>option_map(place Old)(S.table a b)|_=>None end
 |Ctl c=>match tick x with Some b=>extra b c|None=>None end end.
Definition checked p c:=match extra p c with None=>true|Some g=>negb(positive(Ctl c)) && conserved(free_names g)(seq 0((if p then 1 else 0)+arity(Ctl c))) && bound_ok g && graph_arity arity g && (size g<=?16)end.
Lemma extra_rules p c:checked p c=true.
Proof. destruct p,c;try destruct s;reflexivity. Qed.
Lemma tick_spec x b:tick x=Some b->positive x=true /\ arity x=if b then 1 else 0.
Proof. destruct x as[x|c];[destruct x as[k| | | |];try discriminate;destruct k as[n| | | |];try discriminate;destruct n as[a| | | | | | | |];try discriminate;destruct a;try discriminate;destruct s;try discriminate;intros E;inversion E;auto|discriminate]. Qed.
Theorem signature:rules_well_formed positive arity table 16.
Proof. intros x y g T;destruct y as[b|c];[destruct x as[a|c];try discriminate|].
 - assert(H:intact positive arity(Old a)(Old b)g)by(eapply(@inherit _ _ Old S.positive positive S.arity arity S.table 15 a b g (fun _=>eq_refl)(fun _=>eq_refl)S.signature);exact T).
   change(option_map(place Old)(S.table a b)=Some g)in T;destruct(S.table a b)as[r|]eqn:E;try discriminate;inversion T;subst;unfold intact in H;rewrite regraph_size;destruct(@S.signature _ _ _ E)as(_&_&_&_&_&Size);intuition lia.
 - change(match tick x with Some b=>extra b c|None=>None end=Some g)in T;destruct(tick x)as[b|]eqn:X;try discriminate;destruct(tick_spec _ X)as[P A];pose proof(extra_rules b c)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H;rewrite A;destruct H as [[[[N F] B] Ar] L];repeat split;auto using conservation,internal_ok. Qed.
Fixpoint clock {A:Set} n:term symbol A:=match n with 0=>z|S t=>bit(clock t)end.
Fixpoint ladder {A:Set} p n(t:term symbol A):=match n with 0=>t|S m=>op p(ladder p m t)end.
Definition values {A:Set} rw:term symbol A:=ladder RadixReplyMachine.Datum rw endop.
Definition phases {A:Set} n rw:term symbol A:=ladder RadixReplyMachine.Address n(values rw).
Definition word {A:Set} bs:=rename sort(@RadixPorts.bits A bs).
Local Abbreviation run:=(RadixScatterNextLinearTrace.line positive table).
Definition ws {A:Set} n ff hh (o:term symbol A):=bus Width[values n;clock(2*n);clock(2*n);clock n;ff;hh;o].
Definition cs {A:Set} s n i hh(o:term symbol A):=bus(Coord s)[values n;clock(2*n);clock(2*n);clock n;clock i;hh;o].
Definition ads {A:Set} i n hh(o:term symbol A):=bus Address[clock i;phases i n;clock(2*n);clock(2*n);clock n;hh;o].
Definition hs {A:Set} i a n(o:term symbol A):=bus Home[clock i;clock(S i);clock a;phases a n;clock(2*n);clock(2*n);clock n;o].
Definition ready {A:Set} h a n(o:term symbol A):=equation(bus Ready[clock h;templ(clock a)(phases a n)(clock(S h))(clock(2*n))(clock(2*n))(clock n)])o.
Lemma width {A:Set} bs:forall n ff hh(o:term symbol A),
 run(equation(word bs)(ws n ff hh o))(S(length bs))(equation ff(cs Six(n+length bs)0 hh o)).
Proof. induction bs as[|b bs IH];intros;[rewrite Nat.add_0_r;apply RadixScatterNextLinearTrace.once;reflexivity|].
 cbn[length];replace(n+S(length bs))with(S n+length bs)by lia;eapply RadixScatterNextLinearTrace.fire;[|apply IH].
 unfold ws;replace(2*S n)with(S(S(2*n)))by lia;reflexivity. Qed.
Lemma coordinates {A:Set} bs:forall s n i hh(o:term symbol A),
 run(equation(word bs)(cs s n i hh o))(S(length bs))
 (equation(clock(i+length bs))(ads 2(n+2*(length bs-value s))hh o)).
Proof. induction bs as[|b bs IH];intros;[rewrite Nat.add_0_r;cbn [length Nat.sub];rewrite Nat.mul_0_r,Nat.add_0_r;apply RadixScatterNextLinearTrace.once;reflexivity|].
 cbn[length];replace(i+S(length bs))with(S i+length bs)by lia;destruct s.
 { replace(n+2*(S(length bs)-value Zero))with(S(S n)+2*(length bs-value Zero))by(cbn[value];lia);
   eapply RadixScatterNextLinearTrace.fire;[|apply(IH Zero)];unfold cs;replace(2*S(S n))with(S(S(S(S(2*n)))))by lia;reflexivity. }
 all:match goal with |-context[value ?sx]=>replace(S(length bs)-value sx)with(length bs-value(down sx))by(cbn[value down];lia);eapply RadixScatterNextLinearTrace.fire;[|apply(IH(down sx))];reflexivity end. Qed.
Lemma clock_word {A:Set} n:@clock A n=word(repeat false n).
Proof. induction n;[reflexivity|change(@bit A(clock n)=bit(word(repeat false n)));now rewrite IHn]. Qed.
Lemma addresses {A:Set} m:forall i n hh(o:term symbol A),
 run(equation(clock m)(ads i n hh o))(S m)(equation hh(hs 0(i+2*m)n o)).
Proof. induction m;intros;[rewrite Nat.mul_0_r,Nat.add_0_r;apply RadixScatterNextLinearTrace.once;reflexivity|].
 replace(i+2*S m)with(S(S i)+2*m)by lia;eapply RadixScatterNextLinearTrace.fire;[|apply IHm];reflexivity. Qed.
Lemma homes {A:Set} bs:forall i a n(o:term symbol A),
 run(equation(word bs)(hs i a n o))(S(length bs))(ready(i+length bs)a n o).
Proof. induction bs;intros;[rewrite Nat.add_0_r;apply RadixScatterNextLinearTrace.once;reflexivity|].
 cbn[length];replace(i+S(length bs))with(S i+length bs)by lia;eapply RadixScatterNextLinearTrace.fire;[|apply IHbs];reflexivity. Qed.
Definition build {A:Set} ww ff hh(o:term symbol A):=equation(word ww)(ws 0(word ff)(word hh)o).
Definition ranksize w f:=w+2*(f-6).
Theorem build_fields {A:Set} ww ff hh(o:term symbol A):
 let w:=length ww in let f:=length ff in let h:=length hh in
 run(build ww ff hh o)(w+2*f+h+4)(ready h(2+2*f)(ranksize w f)o).
Proof. intros w f h;replace(w+2*f+h+4)with(S w+(S f+(S f+S h)))by lia.
 eapply RadixScatterNextLinearTrace.join;[apply width|].
 eapply RadixScatterNextLinearTrace.join;[apply coordinates|].
 eapply RadixScatterNextLinearTrace.join;[apply addresses|apply homes]. Qed.
Lemma sort_counter {A:Set} n:rename native(rename RadixLevelHost.sort(@RadixPorts.counter A n))=clock n.
Proof. induction n;[reflexivity|change(bit(rename native(rename RadixLevelHost.sort(@RadixPorts.counter A n)))=bit(clock n));now rewrite IHn]. Qed.
Lemma rank_counter {A:Set} n:rename native(@RadixInstalledRank.counter _ RadixLevelHost.seed_rank A n)=clock n.
Proof. induction n;[reflexivity|change(bit(rename native(@RadixInstalledRank.counter _ RadixLevelHost.seed_rank A n))=bit(clock n));now rewrite IHn]. Qed.
Lemma keys_counter {A:Set} n:rename native(@RadixInstalledKeys.counter _ RadixLevelHost.Adj A n)=clock n.
Proof. induction n;[reflexivity|change(bit(rename native(@RadixInstalledKeys.counter _ RadixLevelHost.Adj A n))=bit(clock n));now rewrite IHn]. Qed.
Definition native_ops {A:Set} ps:=rename native(@RadixGatherPairHost.obj _ RadixLevelHost.gather A(RadixReplyController.commands ps)).
Lemma stock_ops {A:Set} p n ps:@native_ops A(repeat p n++ps)=ladder p n(native_ops ps).
Proof. induction n;[reflexivity|change(op p(@native_ops A(repeat p n++ps))=op p(ladder p n(native_ops ps)));now rewrite IHn]. Qed.
Lemma stock_phases {A:Set} aw n:rename native(@RadixLevelDriver.commands aw n A)=phases(S aw)n.
Proof. unfold RadixLevelDriver.commands,RadixReplyValues.phases;change(@native_ops A(repeat RadixReplyMachine.Address (S aw)++repeat RadixReplyMachine.Datum n)=phases(S aw)n).
 rewrite stock_ops;unfold phases;f_equal;unfold values;change(@native_ops A(repeat RadixReplyMachine.Datum n)=ladder RadixReplyMachine.Datum n(native_ops []));rewrite <-stock_ops,app_nil_r;reflexivity. Qed.
Lemma stock_template {A:Set} aw n h:rename native(@RadixGatherDirectoryHost.template A aw n h)=
 templ(clock(S aw))(phases(S aw)n)(clock(S h))(clock(2*n))(clock(2*n))(clock n).
Proof. unfold RadixGatherDirectoryHost.template,RadixLevelDriver.field_head;cbn [rename map];rewrite !sort_counter,stock_phases,keys_counter,rank_counter;reflexivity. Qed.
From PTSrk.ExplicitPTS.research Require RadixScatterNextInputs RadixCatalogCost.
Theorem serial_template {A:Set} b q ww ff hh(o:term symbol A):length ww=NetBits.width b q->length ff=RadixScatterNextInputs.field_for_words q->
 let f:=length ff in let h:=length hh in let rw:=RadixCatalogCost.field_bits b q in let aw:=RadixLevelGather.aw f in
 run(build ww ff hh o)(length ww+2*f+h+4)(equation(bus Ready[rename native(RadixInstalledRank.counter RadixLevelHost.seed_rank h);rename native(RadixGatherDirectoryHost.template aw rw h)])o).
Proof. intros W F f h rw aw;rewrite rank_counter,stock_template.
 assert(N:rw=ranksize(length ww)f)by(unfold rw,ranksize,f;rewrite W,F;unfold NetBits.width,RadixScatterNextInputs.field_for_words,RadixCatalogCost.field_bits;nia).
 assert(T:S aw=2+2*f)by(unfold aw,RadixLevelGather.aw;lia);rewrite T,N;apply build_fields. Qed.
Print Assumptions signature.
Print Assumptions serial_template.
