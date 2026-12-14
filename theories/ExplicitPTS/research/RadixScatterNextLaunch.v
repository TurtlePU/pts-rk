From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetBits RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixScatterNextShared RadixScatterNextPackBanks RadixScatterNextTemplates RadixScatterNextLinearTrace RadixPorts RadixRankPorts RadixAdjacentPorts RadixLevelHost RadixReplyMachine RadixReplyPorts RadixGatherDirectoryPorts RadixScatterNextAffinePorts RadixScatterNextInputs RadixCatalogCost RadixGatherDirectoryHost RadixLevelGather RadixInstalledRank RadixScatterNextPieceProgram RadixGatherPairHost RadixScatterNextMultiPiece RadixScatterNextAllPieces.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module B:=RadixScatterNextPackBanks. Module T:=RadixScatterNextTemplates. Module S:=RadixScatterNextShared. Module K:=S.K.
Inductive cmd:Set:=Finish|Data|Address|DropStep|DropHome|Return.
Inductive symbol:Set:=Old(s:B.symbol)|Ctl(c:cmd).
Definition templ s:=Old(B.Old s).
Definition core s:=Old(B.shared(S.Core s)).
Definition native s:=core(K.Core s).
Definition sort s:=native(RadixLevelHost.sort s).
Definition positive s:=match s with Old a=>B.positive a|_=>false end.
Definition arity s:=match s with Old a=>B.arity a|Ctl Finish=>10|Ctl Data|Ctl Address=>7|Ctl DropStep=>6|Ctl DropHome|Ctl Return=>5 end.
Definition bus {A:Set} c(ws:list(term symbol A)):=node(Ctl c)ws.
Definition z {A:Set}:term symbol A:=node(sort RadixPorts.EndKey)[].
Definition bit {A:Set}(x:term symbol A):=node(sort(RadixPorts.Digit false))[x].
Definition lookup {A:Set} c(ws:list(term symbol A)):=node(native(RadixLevelHost.Lookup c))ws.
Definition endop {A:Set}:term symbol A:=lookup RadixReplyPorts.End[].
Definition datum {A:Set}(x:term symbol A):=lookup(RadixReplyPorts.Op RadixReplyMachine.Datum)[x].
Definition addr {A:Set}(x:term symbol A):=lookup(RadixReplyPorts.Op RadixReplyMachine.Address)[x].
Definition dir {A:Set} c(ws:list(term symbol A)):=node(native(RadixLevelHost.BuildDir c))ws.
Definition ending {A:Set}(parent interval home template rest o:term symbol A):=node(core(K.Piece RadixScatterNextAffinePorts.Begin))
 [interval;node(core K.ToBundle)[parent;node(core K.OpenOutput)[dir RadixGatherDirectoryPorts.Mark[dir RadixGatherDirectoryPorts.Number[home;dir RadixGatherDirectoryPorts.Finish[template;rest;o]]]]]].
Definition enter {A:Set}(key pkt ops ret en:term symbol A):=equation key(node(sort RadixPorts.Iterate)[pkt;lookup RadixReplyPorts.Open[lookup RadixReplyPorts.Next[ops;lookup RadixReplyPorts.ToSort[ret;en]]]]).
Definition v:=@var symbol nat.
Definition start_rule:graph symbol nat:=equation(v 10)(node(templ(T.Ctl T.Width))[endop;z;z;z;v 9;v 4;bus Finish[v 0;v 1;v 2;v 3;v 5;v 6;v 7;v 8;v 11;v 12]]).
Inductive input:Set:=Ready|Leaf|End.
Definition see x:option input:=match x with
 |Old(B.Old(T.Ctl T.Ready))=>Some Ready
 |Old(B.Old(T.Old(S.Core(K.Core(RadixLevelHost.Adj(RadixAdjacentPorts.R(RadixRankPorts.Bit _)))))))=>Some Leaf
 |Old(B.Old(T.Old(S.Core(K.Core(RadixLevelHost.Adj(RadixAdjacentPorts.R RadixRankPorts.End))))))=>Some End|_=>None end.
Definition extra k c:option(graph symbol nat):=match k,c with
 |Ready,Finish=>Some(equation(v 5)(bus Data[endop;v 7;v 8;v 9;v 6;v 2;ending(v 3)(v 4)(v 0)(v 1)(v 10)(v 11)]))
 |Leaf,Data=>Some(equation(v 0)(bus Data[datum(datum(datum(v 1)));v 2;v 3;v 4;v 5;v 6;v 7]))
 |End,Data=>Some(equation(v 1)(bus Address[addr(v 0);bit z;v 2;v 3;v 4;v 5;v 6]))
 |Leaf,Address=>Some(equation(v 0)(bus Address[addr(v 1);bit(bit(v 2));v 3;v 4;v 5;v 6;v 7]))
 |End,Address=>Some(equation(v 2)(bus DropStep[v 3;v 4;v 5;v 6;v 0;v 1]))
 |Leaf,DropStep=>Some(equation(v 0)(bus DropStep[v 1;v 2;v 3;v 4;v 5;v 6]))
 |End,DropStep=>Some(equation(v 0)(bus DropHome[v 1;v 2;v 3;v 4;v 5]))
 |Leaf,DropHome=>Some(equation(v 0)(bus DropHome[v 1;v 2;v 3;v 4;v 5]))
 |End,DropHome=>Some(equation(v 0)(bus Return[z;v 1;v 2;v 3;v 4]))
 |Leaf,Return=>Some(equation(v 0)(bus Return[bit(v 1);v 2;v 3;v 4;v 5]))
 |End,Return=>Some(enter(v 4)(v 1)(v 3)(v 0)(v 2))
 |_,_=>None end.
Definition launchable x y:=match x,y with B.Ctl B.Packed,B.Ctl B.Store=>true|_,_=>false end.
Definition table x y:=match y with Old b=>match x with Old a=>if launchable a b then Some start_rule else option_map(place Old)(B.table a b)|_=>None end
 |Ctl c=>match see x with Some k=>extra k c|None=>None end end.
Definition input_slots k:=match k with Ready=>2|Leaf=>1|End=>0 end.
Lemma seen x k:see x=Some k->positive x=true /\ arity x=input_slots k.
Proof. destruct x as[x|c];[destruct x as[x|c];try discriminate;destruct x as[s|c];[destruct s as[k'| | | |];try discriminate;destruct k' as[n| | | |];try discriminate;destruct n as[a| | | | | | | |];try discriminate;destruct a;try discriminate;destruct s|destruct c]|];try discriminate;intro E;inversion E;auto. Qed.
Definition checked a c:=match extra a c with None=>true|Some g=>negb(positive(Ctl c)) && conserved(free_names g)(seq 0(input_slots a+arity(Ctl c))) && bound_ok g && graph_arity arity g && (size g<=?16)end.
Lemma extra_rules a c:checked a c=true. Proof. destruct a,c;reflexivity. Qed.
Lemma launchable_in a b:launchable a b=true->a=B.Ctl B.Packed /\ b=B.Ctl B.Store.
Proof. destruct a as[at0|ac],b as[bt0|bc];try destruct ac;try destruct bc;try discriminate;auto. Qed.
Theorem signature:rules_well_formed positive arity table 16.
Proof. intros x y g T0;destruct y as[b|c];[destruct x as[a|c];try discriminate|].
 - change((if launchable a b then Some start_rule else option_map(place Old)(B.table a b))=Some g)in T0;destruct(launchable a b)eqn:L.
   + apply launchable_in in L as[-> ->];inversion T0;subst;repeat split;try reflexivity;try (apply conservation;reflexivity);try (apply internal_ok;reflexivity);vm_compute;lia.
   + assert(H:intact positive arity(Old a)(Old b)g)by(eapply(@inherit _ _ Old B.positive positive B.arity arity B.table 16 a b g (fun _=>eq_refl)(fun _=>eq_refl)B.signature);exact T0).
     destruct(B.table a b)as[r|]eqn:E;try discriminate;inversion T0;subst;unfold intact in H;rewrite regraph_size;destruct(@B.signature _ _ _ E)as(_&_&_&_&_&Size);intuition lia.
 - change(match see x with Some a=>extra a c|None=>None end=Some g)in T0;destruct(see x)as[k|]eqn:X;try discriminate;destruct(seen _ X)as[P A];pose proof(extra_rules k c)as H;unfold checked in H;rewrite T0,!andb_true_iff,negb_true_iff,Nat.leb_le in H;rewrite A;destruct H as[[[[N F] Bd] Ar] Size];repeat split;auto using conservation,internal_ok. Qed.
Lemma previous p n g:B.table p n=Some g->table(Old p)(Old n)=Some(place Old g).
Proof. intro H;change((if launchable p n then Some start_rule else option_map(place Old)(B.table p n))=Some(place Old g));destruct(launchable p n)eqn:X;[apply launchable_in in X as [-> ->];discriminate|now rewrite H]. Qed.
Lemma templ_hit p n g:T.table p n=Some g->table(templ p)(templ n)=Some(place templ g).
Proof. intro X;pose proof(@previous(B.Old p)(B.Old n)(place B.Old g)ltac:(change(option_map(place B.Old)(T.table p n)=Some(place B.Old g));now rewrite X))as F;rewrite place_twice in F;exact F. Qed.
Definition word {A:Set} bs:=rename sort(@RadixPorts.bits A bs).
Fixpoint clock {A:Set} (n:nat):term symbol A:=match n with 0=>z|S t=>bit(clock t)end.
Fixpoint ladder {A:Set}(p:RadixReplyMachine.field)n (t:term symbol A):=match n with 0=>t|S m=>lookup(RadixReplyPorts.Op p)[ladder p m t]end.
Definition values {A:Set} n:term symbol A:=ladder RadixReplyMachine.Datum n endop.
Definition phases {A:Set} a n:term symbol A:=ladder RadixReplyMachine.Address a(values n).
Definition head {A:Set} a n h(c1 c2 c3:term symbol A):=node(native(RadixLevelHost.BuildDir RadixGatherDirectoryPorts.Template))
 [node(native(RadixLevelHost.Drive RadixDriveRules.Head))[clock a;phases a n;clock(S h)];c1;c2;c3].
Definition actual {A:Set} a n h:term symbol A:=head a n h(clock(2*n))(clock(2*n))(clock n).
Definition dat {A:Set} n ma st ho ret pkt(en:term symbol A):=bus Data[values n;ma;st;ho;ret;pkt;en].
Definition ad {A:Set} x y n st ho ret pkt(en:term symbol A):=bus Address[phases x n;clock y;st;ho;ret;pkt;en].
Definition ret {A:Set} k pkt en ps (clk:term symbol A):=bus Return[clock k;pkt;en;ps;clk].
Local Abbreviation run:=(RadixScatterNextLinearTrace.line positive table).
Lemma fields {A:Set} bs:forall n ma st ho re pkt(en:term symbol A),run(equation(word bs)(dat n ma st ho re pkt en))(S(length bs))(equation ma(ad 1 1(n+3*length bs)st ho re pkt en)).
Proof. induction bs;intros;[rewrite Nat.mul_0_r,Nat.add_0_r;apply RadixScatterNextLinearTrace.once;reflexivity|].
 cbn[length];replace(n+3*S(length bs))with(S(S(S n))+3*length bs)by lia;eapply RadixScatterNextLinearTrace.fire;[|apply IHbs];reflexivity. Qed.
Lemma addresses {A:Set} bs:forall x y n st ho re pkt(en:term symbol A),run(equation(word bs)(ad x y n st ho re pkt en))(S(length bs))
 (equation st(bus DropStep[ho;re;pkt;en;phases(x+length bs)n;clock(y+2*length bs)])).
Proof. induction bs;intros;[rewrite Nat.mul_0_r,!Nat.add_0_r;apply RadixScatterNextLinearTrace.once;reflexivity|].
 cbn[length];replace(x+S(length bs))with(S x+length bs)by lia;replace(y+2*S(length bs))with(S(S y)+2*length bs)by lia;eapply RadixScatterNextLinearTrace.fire;[|apply IHbs];reflexivity. Qed.
Lemma trim_step {A:Set} bs ho re pkt en ps(clk:term symbol A):run(equation(word bs)(bus DropStep[ho;re;pkt;en;ps;clk]))(S(length bs))(equation ho(bus DropHome[re;pkt;en;ps;clk])).
Proof. induction bs;[apply RadixScatterNextLinearTrace.once;reflexivity|eapply RadixScatterNextLinearTrace.fire;[reflexivity|exact IHbs]]. Qed.
Lemma trim_home {A:Set} bs re pkt en ps(clk:term symbol A):run(equation(word bs)(bus DropHome[re;pkt;en;ps;clk]))(S(length bs))(equation re(ret 0 pkt en ps clk)).
Proof. induction bs;[apply RadixScatterNextLinearTrace.once;reflexivity|eapply RadixScatterNextLinearTrace.fire;[reflexivity|exact IHbs]]. Qed.
Lemma home {A:Set} bs:forall k pkt en ps(clk:term symbol A),run(equation(word bs)(ret k pkt en ps clk))(S(length bs))(enter clk pkt ps(clock(k+length bs))en).
Proof. induction bs;intros;[rewrite Nat.add_0_r;apply RadixScatterNextLinearTrace.once;reflexivity|].
 cbn[length];replace(k+S(length bs))with(S k+length bs)by lia;eapply RadixScatterNextLinearTrace.fire;[|apply IHbs];reflexivity. Qed.
Definition image {A B:Set}(g:A->term symbol B)(t:term T.symbol A):=sub_term g(rename templ t).
Lemma image_node {A B:Set}(g:A->term symbol B)x ws:image g(node x ws)=node(templ x)(map(image g)ws).
Proof. unfold image;cbn [rename sub_term];rewrite map_map;reflexivity. Qed.
Lemma iw {A B:Set}(g:A->term symbol B)bs:image g(T.word bs)=word bs.
Proof. induction bs;[reflexivity|change(node(sort(RadixPorts.Digit a))[image g(T.word bs)]=node(sort(RadixPorts.Digit a))[word bs]);now rewrite IHbs]. Qed.
Lemma ic {A B:Set}(g:A->term symbol B)n:image g(T.clock n)=clock n.
Proof. induction n;[reflexivity|change(bit(image g(T.clock n))=bit(clock n));now rewrite IHn]. Qed.
Lemma il {A B:Set}(g:A->term symbol B)p n t:image g(T.ladder p n t)=ladder p n(image g t).
Proof. induction n;[reflexivity|change(lookup(RadixReplyPorts.Op p)[image g(T.ladder p n t)]=lookup(RadixReplyPorts.Op p)[ladder p n(image g t)]);now rewrite IHn]. Qed.
Lemma ia {A B:Set}(g:A->term symbol B)a n h:image g(T.templ(T.clock a)(T.phases a n)(T.clock(S h))(T.clock(2*n))(T.clock(2*n))(T.clock n))=actual a n h.
Proof. unfold T.templ,T.phases,T.values;rewrite image_node;cbn [map];rewrite image_node;cbn [map];rewrite !ic,!il;reflexivity. Qed.
Definition gauge {A:Set} n:term symbol A:=word(repeat true n).
Definition reserved {A:Set} f h ma st ho cap ww pkt par ds rest(o:term symbol A):=equation(node(Old(B.Ctl B.Packed))[pkt;par;ds;gauge f;gauge h;gauge(S h)])
 (node(Old(B.Ctl B.Store))[word ma;word st;word ho;word cap;word ww;rest;o]).
Definition resume {A:Set} f h ma st ho pkt par ds rest(o:term symbol A):=bus Finish[pkt;par;ds;gauge f;gauge(S h);word ma;word st;word ho;rest;o].
Definition launch {A:Set} f h n pkt par ds rest(o:term symbol A):=enter(clock(1+2*f))pkt(phases(S f)(3*f))(clock(S h))(ending par ds(clock h)(actual(2+2*f)n h)rest o).
Lemma lifted {A:Set} ww ff hh(o:term symbol A):
 run(equation(word ww)(node(templ(T.Ctl T.Width))[endop;z;z;z;word ff;word hh;o]))
 (length ww+2*length ff+length hh+4)
 (equation(node(templ(T.Ctl T.Ready))[clock(length hh);actual(2+2*length ff)(T.ranksize(length ww)(length ff))(length hh)])o).
Proof. pose proof(@RadixScatterNextLinearTrace.install _ _ _ _ templ T.positive positive T.table table (fun _=>eq_refl) templ_hit (fun _:unit=>o) _ _ _ (@T.build_fields unit ww ff hh(var tt)))as F.
 change(run(equation(image(fun _:unit=>o)(T.word ww))(node(templ(T.Ctl T.Width))[endop;z;z;z;image(fun _:unit=>o)(T.word ff);image(fun _:unit=>o)(T.word hh);o]))(length ww+2*length ff+length hh+4)
 (equation(node(templ(T.Ctl T.Ready))[image(fun _:unit=>o)(T.clock(length hh));image(fun _:unit=>o)(T.templ(T.clock(2+2*length ff))(T.phases(2+2*length ff)(T.ranksize(length ww)(length ff)))(T.clock(S(length hh)))(T.clock(2*T.ranksize(length ww)(length ff)))(T.clock(2*T.ranksize(length ww)(length ff)))(T.clock(T.ranksize(length ww)(length ff))))])o))in F.
 now rewrite !iw,ic,ia in F. Qed.
Theorem launch_fields {A:Set} f h ma st ho cap ww pkt par ds rest(o:term symbol A):length ma=f->length st=f->length cap=f->length ho=h->
 run(reserved f h ma st ho cap ww pkt par ds rest o)(length ww+5*f+3*h+12)(launch f h(T.ranksize(length ww)f)pkt par ds rest o).
Proof. intros M T0 C H.
 replace(length ww+5*f+3*h+12)with(S((length ww+2*length cap+length(repeat true h)+4)+S(S(length(repeat true f))+
 (S(length ma)+(S(length st)+(S(length ho)+S(length(repeat true(S h)))))))))by(rewrite !repeat_length;lia).
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|]. eapply RadixScatterNextLinearTrace.join;[apply lifted|].
 rewrite C,repeat_length;eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply(@fields A(repeat true f)0)|]. eapply RadixScatterNextLinearTrace.join;[apply(@addresses A ma 1 1)|].
 eapply RadixScatterNextLinearTrace.join;[apply trim_step|]. eapply RadixScatterNextLinearTrace.join;[apply trim_home|].
 pose proof(@home A(repeat true(S h))0 pkt(ending par ds(clock h)(actual(2+2*f)(T.ranksize(length ww)f)h)rest o)(phases(S f)(3*f))(clock(1+2*f)))as Last.
 rewrite repeat_length in Last;rewrite M,!repeat_length;exact Last. Qed.
From PTSrk.ExplicitPTS.research Require RadixScatterNextPiecePairs RadixReplyController RadixReplyValues RadixScatter RadixGatherPorts RadixOpenPorts.
Lemma iclock {A:Set} n:rename templ(@T.clock A n)=clock n.
Proof. pose proof(@ic A A var n)as H;unfold image in H;now rewrite term_id in H. Qed.
Lemma iprofile {A:Set} a n h:rename native(@RadixGatherDirectoryHost.template A a n h)=actual(S a)n h.
Proof. change(rename(fun x=>templ(T.native x))(@RadixGatherDirectoryHost.template A a n h)=actual(S a)n h).
 rewrite <-rename_twice,T.stock_template;pose proof(@ia A A var(S a)n h)as H;unfold image in H;now rewrite term_id in H. Qed.
Lemma ihome {A:Set} h:rename native(@RadixInstalledRank.counter _ RadixLevelHost.seed_rank A h)=clock h.
Proof. change(rename(fun x=>templ(T.native x))(@RadixInstalledRank.counter _ RadixLevelHost.seed_rank A h)=clock h).
 rewrite <-rename_twice,T.rank_counter;apply iclock. Qed.
Lemma stock_count {A:Set} n:rename core(rename K.sort(@RadixPorts.counter A n))=clock n.
Proof. induction n;[reflexivity|change(bit(rename core(rename K.sort(@RadixPorts.counter A n)))=bit(clock n));now rewrite IHn]. Qed.
Definition stockops {A:Set} ps:=rename core(@RadixGatherPairHost.obj _ K.gather A(RadixReplyController.commands ps)).
Lemma stock_ladder {A:Set} p n ps:@stockops A(repeat p n++ps)=ladder p n(stockops ps).
Proof. induction n;[reflexivity|change(lookup(RadixReplyPorts.Op p)[@stockops A(repeat p n++ps)]=lookup(RadixReplyPorts.Op p)[ladder p n(stockops ps)]);now rewrite IHn]. Qed.
Lemma physical_ops {A:Set}a n:@stockops A(RadixReplyValues.phases a n)=phases(S a)n.
Proof. unfold RadixReplyValues.phases;rewrite stock_ladder;unfold phases;f_equal;unfold values;change(@stockops A(repeat RadixReplyMachine.Datum n)=ladder RadixReplyMachine.Datum n(stockops []));rewrite <-stock_ladder,app_nil_r;reflexivity. Qed.
Definition packets {A:Set} f (t:RadixPartition.rope RadixPorts.bytes):=
 rename core(rename K.sort(@RadixPorts.bucket A(RadixGatherPorts.input(RadixScatterNextMultiPiece.keywidth f)(RadixScatterNextMultiPiece.group_cmp f)(RadixScatterNextInputs.tag_field(RadixScatterNextMultiPiece.keywidth f))(RadixScatterNextMultiPiece.column_value f)t))).
Definition slots {A:Set} par:term symbol A:=rename core(RadixScatterNextPieceProgram.obj(RadixScatterNextPiecePairs.directory par)).
Definition programs {A:Set} d:term symbol A:=rename core(K.obj(RadixScatterNextAffinePorts.directory d)).
Lemma physical_start {A:Set} f h rw t par d(rest o:term RadixLevelHost.symbol A):
 launch f h rw(packets f t)(slots par)(programs d)(rename native rest)(rename native o)=
 place core(RadixGatherPairHost.start K.gather(RadixScatterNextMultiPiece.keywidth f)f(3*f)(S h)(RadixScatterNextMultiPiece.group_cmp f)(RadixScatterNextInputs.tag_field(RadixScatterNextMultiPiece.keywidth f))(RadixScatterNextMultiPiece.column_value f)t
  (K.resume d(RadixScatterNextPieceProgram.pack_cont par(rename K.Core(RadixScatterNextPieceProgram.to_directory(RadixLevelGather.aw f)rw h rest o))))).
Proof. unfold launch,RadixGatherPairHost.start,RadixScatter.scatter_start,RadixGatherPairHost.proceed,RadixGatherPairHost.destination,RadixGatherPairHost.sort,RadixGatherPairHost.cmd.
 unfold K.resume,RadixScatterNextPieceProgram.pack_cont,RadixScatterNextPieceProgram.to_directory,RadixGatherDirectoryHost.finish;cbn [place rename map].
 change(enter(clock(1+2*f))(packets f t)(phases(S f)(3*f))(clock(S h))
 (ending(slots par)(programs d)(clock h)(actual(2+2*f)rw h)(rename native rest)(rename native o))=
 enter(rename core(rename K.sort(RadixPorts.counter(S(RadixScatterNextMultiPiece.keywidth f)))))(packets f t)(stockops(RadixReplyValues.phases f(3*f)))
 (rename core(rename K.sort(RadixPorts.counter(S h))))(ending(slots par)(programs d)(rename core(rename K.Core(RadixInstalledRank.counter RadixLevelHost.seed_rank h)))
 (rename core(rename K.Core(RadixGatherDirectoryHost.template(RadixLevelGather.aw f)rw h)))(rename core(rename K.Core rest))(rename core(rename K.Core o)))).
 rewrite !stock_count,physical_ops,!rename_twice;fold native.
 rewrite ihome,iprofile;unfold RadixScatterNextMultiPiece.keywidth,RadixLevelGather.aw;replace(f+f)with(2*f)by lia;reflexivity. Qed.
Lemma core_table p n:table(core p)(core n)=option_map(place core)(K.table p n).
Proof. change(option_map(place Old)(option_map(place B.Old)(option_map(place T.Old)(S.table(S.Core p)(S.Core n))))=option_map(place core)(K.table p n));rewrite S.core_table;destruct(K.table p n);cbn [option_map];[rewrite !place_twice|];reflexivity. Qed.
Theorem core_run {A:Set}(g z:graph K.symbol A)d w:RAMPortTrace.path K.positive K.table g d w z->RAMPortTrace.path positive table(place core g)d w(place core z).
Proof. induction 1;[constructor|econstructor;[apply (@disjoint_round _ _ core _ _ _ _ (fun _=>eq_refl)core_table);eassumption|assumption]]. Qed.
Print Assumptions launch_fields.
Print Assumptions physical_start.
Print Assumptions signature.
