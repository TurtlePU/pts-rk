From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetBits RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixReplyTraversal SparseViewNames RadixScatterNextAtlasStream.
From PTSrk.ExplicitPTS.research Require RadixScatterNextAtlasCopy RadixScatterNextRawInstruction RadixScatterNextLaunch RadixScatterNextLinearTrace RadixScatterNextEnumerate RadixScatterNextFlatten RadixScatterNextSeams RadixOpenPorts RadixRankPorts RadixAdjacentPorts RadixLevelHost.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module C:=RadixScatterNextAtlasCopy. Module L:=RadixScatterNextLaunch. Module I:=RadixScatterNextRawInstruction.
Module B:=L.B. Module T:=L.T. Module S:=L.S. Module K:=S.K.
Inductive cmd:Set:=Begin|Args|Count(borrow:bool)|Column(input delta:bool)|Counted(high:bool)|CapDone|Loop|AppendJob|Bump(find:bool)|Rebuild(b:bool)|TwoMasks|RowNext|Plan.
Inductive symbol:Set:=Old(s:L.symbol)|Cop(c:C.cmd)|Ctl(c:cmd).
Definition sort s:=Old(L.sort s).
Definition copier s:=match s with C.Sort a=>sort a|C.Ctl c=>Cop c end.
Definition positive s:=match s with Old a=>L.positive a|Cop c=>C.positive(C.Ctl c)|Ctl(Counted _)|Ctl TwoMasks|Ctl Plan=>true|_=>false end.
Definition arity s:=match s with Old a=>L.arity a|Cop c=>C.arity(C.Ctl c)|Ctl Begin|Ctl(Count _)|Ctl(Column _ _)|Ctl(Bump _)|Ctl(Rebuild _)=>1|Ctl Args|Ctl TwoMasks=>2
 |Ctl(Counted _)|Ctl CapDone|Ctl Plan=>3|Ctl Loop|Ctl AppendJob=>4|Ctl RowNext=>5 end.
Definition data s:=match s with Old(L.Old(B.Old(T.Old(S.Core(K.Core(RadixLevelHost.Adj a))))))=>option_map C.Sort(RadixLevelHost.as_sort a)
 |Cop c=>Some(C.Ctl c)|_=>None end.
Lemma data_returns s:data(copier s)=Some s.
Proof. destruct s as[a|c];[change(option_map C.Sort(RadixLevelHost.as_sort(RadixAdjacentPorts.sort_label a))=Some(C.Sort a));now rewrite RadixLevelHost.sort_decodes|reflexivity]. Qed.
Lemma data_rep x s:data x=Some s->copier s=x.
Proof. destruct x as[x|c|c];[destruct x as[x|c];try discriminate;destruct x as[x|c];try discriminate;destruct x as[s'|c];try discriminate;destruct s' as[k| | | |];try discriminate;destruct k as[n| | | |];try discriminate;destruct n as[a| | | | | | | |];try discriminate;
 cbn [data];destruct(RadixLevelHost.as_sort a)as[t|]eqn:E;try discriminate;intros H;inversion H;subst;symmetry;unfold copier,sort,L.sort,L.native,L.core,B.shared,RadixLevelHost.sort;now rewrite(RadixLevelHost.sort_faithful _ E)|intros E;inversion E;reflexivity|discriminate]. Qed.
Definition c {A:Set}s(ws:list(term symbol A)):=node(Ctl s)ws.
Definition z {A:Set}:term symbol A:=node(sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(t:term symbol A):=node(sort(RadixPorts.Digit b))[t].
Definition pair {A:Set}(l r:term symbol A):=node(sort RadixPorts.Single)[l;r].
Definition cons_ {A:Set}(l r:term symbol A):=node(sort RadixPorts.Branch)[l;r].
Definition v:=@var symbol nat.
Inductive input:Set:=Pair|Nil|Digit(b:bool)|Wide(hi:bool)|Copies|Masks.
Definition decode x:=match x with Ctl(Counted hi)=>Some(Wide hi)|Ctl TwoMasks=>Some Masks|_=>match data x with Some(C.Sort RadixPorts.Single)=>Some Pair
 |Some(C.Sort RadixPorts.EndKey)=>Some Nil|Some(C.Sort(RadixPorts.Digit b))=>Some(Digit b)|Some(C.Ctl C.Doubled)=>Some Copies|_=>None end end.
Definition tag k:=match k with Pair=>sort RadixPorts.Single|Nil=>sort RadixPorts.EndKey|Digit b=>sort(RadixPorts.Digit b)|Wide b=>Ctl(Counted b)|Copies=>Cop C.Doubled|Masks=>Ctl TwoMasks end.
Definition extra k op:option(graph symbol nat):=match k,op with
 |Pair,Begin=>Some(equation(v 1)(c Args[v 0;v 2]))
 |Pair,Args=>Some(equation(v 0)(c(Count true)[c CapDone[v 2;v 1;v 3]]))
 |Digit b,Count borrow=>Some(equation(v 0)(c(Count(borrow && negb b))[c(Column b(xorb b borrow))[v 1]]))
 |Nil,Count _=>Some(equation(c(Counted false)[z;z;z])(v 0))
 |Wide hi,Column b delta=>let yes:=hi||delta in Some(equation(c(Counted yes)[bit b(v 0);bit false(v 1);(if yes then bit true(v 2)else v 2)])(v 3))
 |Wide _,CapDone=>Some(equation(v 2)(c Loop[pair(v 3)(pair(v 0)(v 4));v 1;z;v 5]))
 |Nil,Loop=>Some(equation(c Plan[v 0;v 1;v 2])(v 3))
 |Digit true,Loop=>Some(equation(v 1)(node(Cop C.Copy)[c AppendJob[v 0;v 2;v 3;v 4]]))
 |Copies,AppendJob=>Some(equation(v 3)(c(Bump true)[c RowNext[v 0;v 1;v 2;v 4;v 5]]))
 |Digit b,Bump find=>Some(equation(v 0)(c(Bump(find && b))[c(Rebuild(b||find))[v 1]]))
 |Nil,Bump _=>Some(equation(c TwoMasks[z;z])(v 0))
 |Masks,Rebuild b=>Some(equation(c TwoMasks[bit b(v 0);bit b(v 1)])(v 2))
 |Masks,RowNext=>Some(equation(v 4)(c Loop[v 2;v 0;cons_(pair(v 3)(v 1))(v 5);v 6]))
 |_,_=>None end.
Definition copied x c:=match data x with Some p=>option_map(place copier)(C.table p(C.Ctl c))|None=>None end.
Definition table x y:=match y with Old b=>match x with Old a=>option_map(place Old)(L.table a b)|_=>None end|Cop c=>copied x c|Ctl c=>match decode x with Some k=>extra k c|None=>None end end.
Lemma copy_pol s:positive(copier s)=C.positive s. Proof. destruct s;[destruct s|];reflexivity. Qed.
Lemma copy_ar s:arity(copier s)=C.arity s. Proof. destruct s;[destruct s|];reflexivity. Qed.
Lemma copy_hit p n g:C.table p n=Some g->table(copier p)(copier n)=Some(place copier g).
Proof. destruct n as[a|c];[destruct p as[p|p];destruct p,a;discriminate|change(C.table p(C.Ctl c)=Some g->copied(copier p)c=Some(place copier g));unfold copied;rewrite data_returns;intros ->;reflexivity]. Qed.
Lemma decoded x k:decode x=Some k->x=tag k.
Proof. destruct x as[a|c0|c0];[|destruct c0;try discriminate;intro E;inversion E;reflexivity|destruct c0;try discriminate;intro E;inversion E;reflexivity].
 change(match data(Old a)with Some(C.Sort RadixPorts.Single)=>Some Pair|Some(C.Sort RadixPorts.EndKey)=>Some Nil|Some(C.Sort(RadixPorts.Digit b))=>Some(Digit b)|Some(C.Ctl C.Doubled)=>Some Copies|_=>None end=Some k->Old a=tag k).
 destruct(data(Old a))as[[s|j]|]eqn:E;try discriminate;apply data_rep in E;destruct s||destruct j;try discriminate;intro Q;inversion Q;subst;symmetry;exact E. Qed.
Definition checked a c':=match extra a c' with None=>true|Some g=>positive(tag a) && negb(positive(Ctl c')) && conserved(free_names g)(seq 0(arity(tag a)+arity(Ctl c'))) && bound_ok g && graph_arity arity g && (size g<=?16)end.
Lemma extra_rules a c':checked a c'=true.
Proof. destruct a,c';repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 16.
Proof. intros x y g T0;destruct y as[b|c0|c0].
 - destruct x as[a|a|a];try discriminate;assert(H:intact positive arity(Old a)(Old b)g)by(eapply(@inherit _ _ Old L.positive positive L.arity arity L.table 16 a b g (fun _=>eq_refl)(fun _=>eq_refl)L.signature);exact T0).
   change(option_map(place Old)(L.table a b)=Some g)in T0;destruct(L.table a b)as[r|]eqn:E;try discriminate;inversion T0;subst;unfold intact in H;rewrite regraph_size;destruct(@L.signature _ _ _ E)as(_&_&_&_&_&Size);intuition lia.
 - change(copied x c0=Some g)in T0;unfold copied in T0;destruct(data x)as[p|]eqn:E;try discriminate;apply data_rep in E;subst x.
   assert(H:intact positive arity(copier p)(copier(C.Ctl c0))g)by(eapply(@inherit _ _ copier C.positive positive C.arity arity C.table 6 p(C.Ctl c0)g copy_pol copy_ar C.signature);exact T0).
   destruct(C.table p(C.Ctl c0))as[r|]eqn:U;try discriminate;inversion T0;subst;unfold intact in H;rewrite regraph_size;destruct(@C.signature _ _ _ U)as(_&_&_&_&_&Size);intuition lia.
 - change(match decode x with Some a=>extra a c0|None=>None end=Some g)in T0;destruct(decode x)as[k|]eqn:E;try discriminate;apply decoded in E;subst;pose proof(extra_rules k c0)as H;unfold checked in H;rewrite T0,!andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[Pol N] F] Bd] Ar] Size];repeat split;auto using conservation,internal_ok. Qed.
Definition word {X:Set} bs:=rename sort(@RadixPorts.bits X bs).
Definition gauge {X:Set} n:term symbol X:=word(repeat true n).
Definition mask j f:=RadixScatterNextSeams.mask j f.
Definition source {X:Set} f n vs ww:term symbol X:=C.object copier(C.package f n vs ww).
Lemma source_shape {X:Set} f n vs ww:@source X f n vs ww=pair(rename sort(atlas_wire f vs))(pair(word(digits f n))(word ww)).
Proof. change(pair(@C.object _ copier X(C.atlas_form f vs))(pair(C.object copier(C.Word(digits f n)))(C.object copier(C.Word ww)))=pair(rename sort(atlas_wire f vs))(pair(word(digits f n))(word ww)));rewrite C.atlas_rep,!C.object_bit;reflexivity. Qed.
Definition wi:=RadixScatterNextFlatten.home_width.
Definition preds:=RadixScatterNextEnumerate.pred_word.
Definition counted {X:Set} bs borrow(o:term symbol X):=let n:=number(preds borrow bs)in
 equation(c(Counted(0<?n))[word bs;word(repeat false(length bs));gauge(wi n)])o.
Local Abbreviation run:=(RadixScatterNextLinearTrace.line positive table).
Lemma count_run {X:Set} bs:forall borrow(o:term symbol X),run(equation(word bs)(c(Count borrow)[o]))(2*length bs+1)(counted bs borrow o).
Proof. induction bs as[|b bs IH];intros;[apply RadixScatterNextLinearTrace.once;reflexivity|]. cbn[length];replace(2*S(length bs)+1)with(S((2*length bs+1)+1))by lia.
 eapply RadixScatterNextLinearTrace.fire with(g:=equation(word bs)(c(Count(borrow && negb b))[c(Column b(xorb b borrow))[o]]));[destruct b;reflexivity|]. eapply RadixScatterNextLinearTrace.join;[apply(IH(borrow && negb b)(c(Column b(xorb b borrow))[o]))|].
 apply RadixScatterNextLinearTrace.once;unfold counted;cbn [length preds RadixScatterNextEnumerate.pred_word number].
 set(n:=number(preds(borrow && negb b)bs));set(delta:=xorb b borrow).
 destruct(Nat.eq_dec n 0)as[Zero|Pos];[rewrite Zero;destruct delta;reflexivity|].
 unfold wi;rewrite(@RadixScatterNextFlatten.width_bit delta n ltac:(lia)),(proj2(Nat.ltb_lt 0 n)ltac:(lia)),(proj2(Nat.ltb_lt 0(Nat.b2n delta+2*n))ltac:(lia));reflexivity. Qed.
Lemma cap_run {X:Set} f n(o:term symbol X):0<n<2^f->run(equation(word(digits f n))(c(Count true)[o]))(2*f+1)
 (equation(c(Counted(0<?n-1))[word(digits f n);word(mask 0 f);gauge(Nat.log2_up n)])o).
Proof. intros[P F];pose proof(@count_run X(digits f n)true o)as T0;unfold counted,preds in T0;rewrite RadixScatterNextEnumerate.pred_bits in T0 by(rewrite ?digits_number;auto).
 rewrite !digits_length,(@digits_number f n F) in T0;rewrite !digits_number in T0 by lia;unfold wi,RadixScatterNextFlatten.home_width in T0;replace(S(n-1))with n in T0 by lia.
 unfold mask,RadixScatterNextSeams.mask;cbn [repeat List.app];rewrite Nat.sub_0_r;exact T0. Qed.
Fixpoint fill yes bs:=match bs with []=>[]|b::tl=>(b||yes)::fill(yes&&b)tl end.
Lemma bump_run {X:Set} bs:forall yes(o:term symbol X),run(equation(word bs)(c(Bump yes)[o]))(2*length bs+1)(equation(c TwoMasks[word(fill yes bs);word(fill yes bs)])o).
Proof. induction bs;intros;[apply RadixScatterNextLinearTrace.once;reflexivity|];cbn[length];replace(2*S(length bs)+1)with(S((2*length bs+1)+1))by lia.
 eapply RadixScatterNextLinearTrace.fire with(g:=equation(word bs)(c(Bump(yes && a))[c(Rebuild(a||yes))[o]]));[destruct a;reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply(IHbs(yes&&a)(c(Rebuild(a||yes))[o]))|apply RadixScatterNextLinearTrace.once;reflexivity]. Qed.
Lemma fill_false bs:fill false bs=bs.
Proof. induction bs;[reflexivity|];cbn[fill andb];rewrite orb_false_r,IHbs;reflexivity. Qed.
Lemma fill_mask j f:j<f->fill true(mask j f)=mask(S j)f.
Proof. unfold mask,RadixScatterNextSeams.mask;intro Small;replace(f-j)with(S(f-S j))by lia;generalize(f-S j);intro n;induction j;
 [change(true::fill false(repeat false n)=true::repeat false n);rewrite fill_false;reflexivity|cbn[repeat List.app fill andb orb];f_equal;apply IHj;lia]. Qed.
Lemma bump_mask {X:Set} j f(o:term symbol X):j<f->run(equation(word(mask j f))(c(Bump true)[o]))(2*f+1)(equation(c TwoMasks[word(mask(S j)f);word(mask(S j)f)])o).
Proof. intro F;pose proof(@bump_run X(mask j f)true o)as T0;rewrite fill_mask,I.mask_len in T0 by lia;exact T0. Qed.
Fixpoint pending {X:Set} f j n(pkg acc:term symbol X):=match n with 0=>acc|S m=>pending f(S j)m pkg(cons_(pair pkg(word(mask(S j)f)))acc)end.
Definition loop {X:Set} f j n(pkg acc o:term symbol X):=equation(gauge n)(c Loop[pkg;word(mask j f);acc;o]).
Definition complete {X:Set} f j n(pkg acc o:term symbol X):=equation(c Plan[pkg;word(mask(j+n)f);pending f j n pkg acc])o.
Local Abbreviation path:=(RAMPortTrace.path positive table).
Theorem schedule {X:Set} t f n:forall j(acc o:term symbol X),j+n<=f->
 let pkg:=C.object copier t in exists d,path(loop f j n pkg acc o)d(n*(C.fee t+2*f+4)+1)(complete f j n pkg acc o) /\ d<=n*(C.depth t+2*f+4)+1.
Proof. induction n as[|n IH];intros j acc o F pkg.
 - exists 1;split;[unfold complete;rewrite Nat.add_0_r;apply one,firing;reflexivity|lia].
 - set(rest:=c AppendJob[gauge n;word(mask j f);acc;o]);destruct(@C.duplicate _ copier positive table copy_pol copy_hit X t rest)as[dc [Dup D]];fold pkg in Dup.
   set(next:=c RowNext[pkg;pkg;gauge n;acc;o]);set(put:=cons_(pair pkg(word(mask(S j)f)))acc);destruct(IH(S j)put o ltac:(lia))as[dr [Run R]].
   exists(1+(dc+(1+(2*f+1+(1+dr)))));split;[|lia].
   replace(S n*(C.fee t+2*f+4)+1)with(1+(C.fee t+(1+(2*f+1+(1+(n*(C.fee t+2*f+4)+1))))))by lia.
   eapply step with(v:=1)(u:=equation pkg(node(Cop C.Copy)[rest]));[apply firing;reflexivity|].
   eapply link;[exact Dup|]. eapply step with(v:=1)(u:=equation(word(mask j f))(c(Bump true)[next]));[apply firing;reflexivity|].
   eapply link;[apply RadixScatterNextLinearTrace.trace,bump_mask;lia|]. eapply step with(v:=1)(u:=loop f(S j)n pkg put o);[apply firing;reflexivity|].
   unfold complete;cbn [pending];replace(j+S n)with(S j+n)by lia;exact Run. Qed.
Definition distributed {X:Set} f n vs ww(o:term symbol X):=complete f 0(Nat.log2_up n)(source f n vs ww)z o.
Theorem distribute {X:Set}f n vs ww(o:term symbol X):0<n<2^f->
 let t:=C.package f n vs ww in let k:=Nat.log2_up n in exists d,
 path(equation(source f n vs ww)(c Begin[o]))d(2*f+4+(k*(C.fee t+2*f+4)+1))(distributed f n vs ww o) /\d<=2*f+4+(k*(C.depth t+2*f+4)+1).
Proof. intros F t k;assert(K:k<=f)by(unfold k;apply Nat.log2_up_le_pow2;lia).
 destruct(@schedule X t f k 0 z o K)as[d[Run D]];exists(2*f+4+d);split;[|lia].
 replace(2*f+4+d)with(1+(1+(2*f+1+(1+d))))by lia;replace(2*f+4+(k*(C.fee t+2*f+4)+1))with(1+(1+(2*f+1+(1+(k*(C.fee t+2*f+4)+1)))))by lia.
 rewrite source_shape;eapply step with(v:=1);[apply firing;reflexivity|];eapply step with(v:=1);[apply firing;reflexivity|].
 eapply link;[apply RadixScatterNextLinearTrace.trace,cap_run;assumption|];eapply step with(v:=1);[apply firing;reflexivity|].
 unfold loop in Run;fold k t;unfold t in Run;change(C.object copier(C.package f n vs ww))with(@source X f n vs ww)in Run;rewrite source_shape in Run at 1;exact Run. Qed.
Print Assumptions distribute.
Print Assumptions signature.
From PTSrk.ExplicitPTS Require Import Serial RecordCodec CompactRecords RAMPreparedFile.
From PTSrk.ExplicitPTS.research Require RadixScatterNextCatalogPlan RadixCatalog RadixScatterNextInputs RadixPaddedGather RadixWork RadixOperands.
Theorem serial_distribution {X:Set} ts q b ww(o:term symbol X):RadixCatalog.operands_size ts<=q->0<b->length ww=NetBits.width b q->
 let f:=RadixScatterNextInputs.field_for_words q in let n:=Serial.bits b q in let vs:=RadixCatalog.padded_atlas ts in let cap:=length(RadixCatalog.catalog_bank ts) in let J:=RadixCatalog.exponent ts in
 exists d w,path(equation(source f cap vs ww)(c Begin[o]))d w(complete f 0 J(source f cap vs ww)z o) /\ d<=(600+8*b)*(n+1) /\w<=(800+8*b)*(n+1)*Nat.log2_up(n+2).
Proof. intros Fit B0 WW f n vs cap J;set(e:=NetBits.exponent q);pose proof(@I.catalog_scalars ts q 0 Fit)as[E [El [F [_ [_ [P [V N]]]]]]];fold f e vs cap in E,El,F,P,V,N.
 assert(C0:cap=S(RadixCatalog.operands_size ts))by(apply RadixPaddedGather.data_length).
 assert(JE:Nat.log2_up cap=J)by(unfold J,RadixCatalog.exponent;now rewrite C0).
 assert(Jlim:J<=e)by(unfold J,e,RadixCatalog.exponent,NetBits.exponent;apply Nat.log2_up_le_mono;lia).
 pose proof(@RadixScatterNextCatalogPlan.capacity q)as Max;fold f in Max;assert(Cap:0<cap<2^f)by nia.
 destruct(@distribute X f cap vs ww o Cap)as[d[Run D]];unfold distributed in Run;rewrite JE in Run,D.
 pose proof(@C.package_fee f cap vs ww)as Work;pose proof(@C.package_depth f cap vs ww)as Span;
 set(t:=C.package f cap vs ww)in *;exists d,(2*f+4+(J*(C.fee t+2*f+4)+1));split;[exact Run|].
 assert(W:length ww=b*e)by(apply WW).
 pose proof(@RadixWork.serial_padding b q B0)as Bits;pose proof(@RadixWork.word_count_le_bits b q B0)as Words;fold e n in Bits,Words.
 assert(JN:J<=Nat.log2_up(n+2))by(unfold J,RadixCatalog.exponent;apply Nat.log2_up_le_mono;lia).
 assert(XS:C.depth t+2*f+4<=3*(6*(q+1)+6*(q+1))+2*(8*e)+2*(b*e)+11+2*(8*e)+4).
 { apply Nat.add_le_mono_r,Nat.add_le_mono;[eapply Nat.le_trans;[exact Span|];rewrite W;repeat first[apply Nat.le_refl|exact P|exact V|exact F|apply Nat.add_le_mono|apply Nat.mul_le_mono]|apply Nat.mul_le_mono_l,F]. }
 assert(XW:C.fee t+2*f+4<=(4*(8*e)+10)*(6*(q+1))+4*(6*(q+1))+2*(8*e)+2*(b*e)+11+2*(8*e)+4).
 { apply Nat.add_le_mono_r,Nat.add_le_mono;[eapply Nat.le_trans;[exact Work|];rewrite W;repeat first[apply Nat.le_refl|exact P|exact V|exact F|apply Nat.add_le_mono|apply Nat.mul_le_mono]|apply Nat.mul_le_mono_l,F]. }
 assert(H:1<=Nat.log2_up(n+2))by(change(Nat.log2_up 2<=Nat.log2_up(n+2));apply Nat.log2_up_le_mono;lia).
 assert(EE:e*e<=(q+1)*e)by(apply Nat.mul_le_mono_r,El).
 assert(BE:b*((q+1)*e)<=b*(2*(n+1)))by(apply Nat.mul_le_mono_l,Bits).
 assert(BEE:b*(e*e)<=b*((q+1)*e))by(apply Nat.mul_le_mono_l,EE).
 split.
 - assert(US:d<=2*(8*e)+4+(e*(3*(6*(q+1)+6*(q+1))+2*(8*e)+2*(b*e)+11+2*(8*e)+4)+1))by(eapply Nat.le_trans;[exact D|];repeat first[apply Nat.le_refl|exact XS|exact F|exact Jlim|apply Nat.add_le_mono|apply Nat.mul_le_mono]).
   eapply Nat.le_trans;[exact US|];clear -El Bits E EE BE BEE;nia.
 - assert(UW:2*f+4+(J*(C.fee t+2*f+4)+1)<=2*(8*e)+4+(Nat.log2_up(n+2)*((4*(8*e)+10)*(6*(q+1))+4*(6*(q+1))+2*(8*e)+2*(b*e)+11+2*(8*e)+4)+1))by(repeat first[apply Nat.le_refl|exact XW|exact F|exact JN|apply Nat.add_le_mono|apply Nat.mul_le_mono]).
   eapply Nat.le_trans;[exact UW|].
   set(uu:=(4*(8*e)+10)*(6*(q+1))+4*(6*(q+1))+2*(8*e)+2*(b*e)+11+2*(8*e)+4).
   assert(Bu:2*(8*e)+4+(uu+1)<=(800+8*b)*(n+1))by(unfold uu;clear -Bits E BE;nia).
   eapply Nat.le_trans;[|apply Nat.mul_le_mono_r;exact Bu];clear -H;nia. Qed.
Print Assumptions serial_distribution.
