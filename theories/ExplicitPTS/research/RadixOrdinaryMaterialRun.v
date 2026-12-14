From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetAdd NetVector PRAMNames Framing RAMPlacement Intervals Streaming CompactRecords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryMaterial.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryLift RadixRAMContract RadixRAMCursor RadixRAMBuild RadixBackendIndexed RadixBackendWire RadixOrdinaryRecords.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition blanks n:=repeat false n.
Definition startbit n first:=match n with 0=>[]|S r=>first::blanks r end.
Lemma no_bit n:startbit n false=blanks n. Proof. destruct n;reflexivity. Qed.
Definition template {U:Set} bs first(o:term label U):=equation(word bs)(c(Template first)[o]).
Definition five {U:Set} bs first(o:term label U):=let n:=length bs in equation(c Five[word bs;word(blanks n);word(startbit n first);word(blanks n);word(blanks n)])o.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Lemma generate {U:Set} bs:forall first(o:term label U),RadixBackendWire.path pos table(template bs first o)(1+2*length bs)(1+2*length bs)(five bs first o).
Proof. induction bs as[|a bs IH];intros first o;[destruct first;fire|].
 replace(1+2*length(a::bs))with(1+((1+2*length bs)+1))by(cbn[length];lia).
 eapply RadixBackendWire.link with(h:=template bs false(c(Frame a first)[o]));[fire|];eapply RadixBackendWire.link;[apply IH|];unfold five;rewrite no_bit;fire. Qed.
Definition zeroes {U:Set}(bs:list bool)(o:term label U):=let z:=word(blanks(length bs))in equation(c Zeroes[z;z])o.
Lemma discard_to_zero {U:Set} bs:forall o:term label U,RadixBackendWire.path pos table(equation(word bs)(c Blank[o]))(1+2*length bs)(1+2*length bs)(zeroes bs o).
Proof. induction bs as[|a bs IH];intros o;[fire|];replace(1+2*length(a::bs))with(1+((1+2*length bs)+1))by(cbn[length];lia).
 eapply RadixBackendWire.link with(h:=equation(word bs)(c Blank[c BlankBack[o]]));[fire|];eapply RadixBackendWire.link;[apply IH|fire]. Qed.
Lemma word_g {U V:Set} bs(f:U->term label V):sub_term f(@word U bs)=word bs.
Proof. induction bs as[|b bs I];[reflexivity|change(digit b(sub_term f(word bs))=digit b(word bs));now rewrite I]. Qed.
Lemma data_g {U V:Set} es(f:U->term label V):sub_term f(@cells U es)=cells es.
Proof. induction es as[|[[s a]d]es I];[reflexivity|change(cell s(sub_term f(word a))(sub_term f(word d))(sub_term f(cells es))=cell s(word a)(word d)(cells es));now rewrite !word_g,I]. Qed.
Definition tr n:=K(RadixRAMContract.cur(RadixRAMCursor.tr n)).
Lemma store_g {U V:Set} t(f:U->term label V):sub_term f(@store U t)=store t.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ K(fun X=>@RadixRAMContract.store X t));intros X Y h;apply RadixRAMContract.cur_store. Qed.
Definition marker_record n:RadixBackendIndexed.entry:=(rel(rGlobal 0),blanks n,blanks n).
Lemma same_zero n:number(blanks n)=0. Proof. apply RadixRAMBuild.initial_zero. Qed.
Lemma marker_text n:RadixRAMCursor.observe(marker_record n)=(global_token 0,0).
Proof. change((global_token(number(blanks n)),number(blanks n))=(global_token 0,0));now rewrite same_zero. Qed.
Theorem singleton_marker {U:Set} w t p(o:term label U):length p=w->let es:=[marker_record w]in
 RadixBackendWire.path pos table(make(store t)(marker p)o)(1+((1+2*length p)+1))(1+((1+2*length p)+1))(done_ t es o) /\
 map RadixRAMCursor.observe es=Streaming.annotate 0(ClosedTarget.symbol 0) /\Forall(RadixBackendIndexed.uniform w)es.
Proof. intros <- es;split.
 - eapply RadixBackendWire.link with(h:=equation(word p)(c Blank[c Marker[store t;o]]));[fire|];eapply RadixBackendWire.link;[apply discard_to_zero|fire].
 - split;[unfold es;cbn[map];now rewrite marker_text|constructor;[split;apply repeat_length|constructor]]. Qed.
Lemma get_zeros {U:Set} p(o:term label U):RadixBackendWire.path pos table(equation(word p)(k(RadixRAMContract.base RadixRAMBuild.Zero)[o]))(1+2*length p)(1+2*length p)
 (equation(k(RadixRAMContract.base RadixRAMBuild.Zeroed)[word p;word(blanks(length p))])o).
Proof. pose proof(@RadixRAMContract.zeros unit p(var tt))as P;pose proof(@RadixBackendWire.transferred _ _ _ _ K(fun _:unit=>o)RadixRAMContract.pos pos RadixRAMContract.table table(fun _=>eq_refl)native _ _ _ _ P)as Run.
 change(RadixBackendWire.path pos table(equation(sub_term(fun _:unit=>o)(word p))(k(RadixRAMContract.base RadixRAMBuild.Zero)[o])) (1+2*length p)(1+2*length p)
 (equation(k(RadixRAMContract.base RadixRAMBuild.Zeroed)[sub_term(fun _:unit=>o)(word p);sub_term(fun _:unit=>o)(word(blanks(length p)))])o))in Run;now rewrite !word_g in Run. Qed.
Theorem leaf {U:Set} w rs t p x(o:term label U):RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length rs<2^w->length p=w->placed(map RadixBackendIndexed.decoded rs)(number p)(raw_node x)->
 exists es n,RadixBackendWire.path pos table(make(store t)(leafg p)o)n n(done_ t es o) /\map RadixRAMCursor.observe es=Streaming.annotate 0 x /\Forall(RadixBackendIndexed.uniform w)es /\ n<=(nodes(raw_node x)+1)*(36*w+58)+2*w+3.
Proof. intros Reg Width Cap L Px;destruct(@RadixRAMContract.from_directory unit w rs t p x(var tt)Reg Width Cap L Px)as(es&n&P&D&F&N&Cst).
 pose proof(@RadixBackendWire.transferred _ _ _ _ K(fun _:unit=>o)RadixRAMContract.pos pos RadixRAMContract.table table(fun _=>eq_refl)native _ _ _ _ P)as Run.
 change(RadixBackendWire.path pos table(drain(sub_term(fun _:unit=>o)(store t))(task(sub_term(fun _:unit=>o)(word p))(sub_term(fun _:unit=>o)(word(blanks w)))todo)o)n n
 (collected(sub_term(fun _:unit=>o)(store t))(sub_term(fun _:unit=>o)(cells es))o))in Run;rewrite !word_g,!store_g,!data_g in Run.
 exists es,(1+((1+2*length p)+(1+n)));split;[|repeat split;auto;lia].
 eapply RadixBackendWire.link with(h:=equation(word p)(k(RadixRAMContract.base RadixRAMBuild.Zero)[c One[store t;o]]));[fire|];eapply RadixBackendWire.link;[apply get_zeros|].
 rewrite <-L in Run;eapply RadixBackendWire.link;[fire|exact Run]. Qed.
Print Assumptions generate.
Print Assumptions singleton_marker.
Print Assumptions leaf.
Definition installed s:=K(RadixRAMContract.cur s).
Lemma cursor_rules p n:table(installed p)(installed n)=option_map(place installed)(RadixRAMCursor.table p n).
Proof. unfold installed;rewrite native,RadixRAMContract.cur_rules;destruct(RadixRAMCursor.table p n);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Lemma curword {U V:Set} bs(f:U->term label V):sub_term f(rename installed(@RadixRAMCursor.word U bs))=word bs.
Proof. unfold installed;rewrite <-rename_twice,RadixRAMContract.lift_cur_word;apply word_g. Qed.
Lemma curstore {U V:Set} t(f:U->term label V):sub_term f(rename installed(@RadixRAMCursor.store U t))=store t.
Proof. unfold installed;rewrite <-rename_twice;apply store_g. Qed.
Lemma curcells {U V:Set} es(f:U->term label V):sub_term f(rename installed(@RadixRAMCursor.entries U es))=cells es.
Proof. induction es as[|[[s a]d]es I];[reflexivity|cbn[RadixRAMCursor.entries rename sub_term map];rewrite !curword,I;reflexivity]. Qed.
Definition pi_record w:RadixBackendIndexed.entry:=(rel rPi,blanks w,blanks w).
Lemma pi_read w:RadixRAMCursor.observe(pi_record w)=(binary_token ClosedTarget.prod_tag,0).
Proof. unfold RadixRAMCursor.observe,pi_record,RadixRAMCursor.content,RadixBackendScope.scope_tag;cbn[fst snd];now rewrite same_zero. Qed.
Lemma unit_value w:0<w->length(startbit w true)=w /\ number(startbit w true)=1.
Proof. destruct w;[lia|intros _;split;[cbn[startbit length];unfold blanks;now rewrite repeat_length|change (1+2*number(blanks w)=1);now rewrite same_zero]]. Qed.
Theorem virtual_product {U:Set} w rs t p q x y(o:term label U):RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length rs+1<2^w->0<w->length p=w->length q=w->
 placed(map RadixBackendIndexed.decoded rs)(number p)(raw_node x)->placed(map RadixBackendIndexed.decoded rs)(number q)(raw_node y)->
 exists es n,RadixBackendWire.path pos table(make(store t)(productg p q)o)n n(done_ t es o) /\
 map RadixRAMCursor.observe es=Streaming.annotate 0(ClosedTarget.node ClosedTarget.prod_tag x y) /\Forall(RadixBackendIndexed.uniform w)es /\
 n<=(S(nodes(raw_node x)+nodes(raw_node y)))*(36*w+58)+2*w+4.
Proof. intros Reg Width Cap Wp Lp Lq X Y;set(z:=blanks w);set(u:=startbit w true);destruct(@unit_value w Wp)as[Lu Nu];fold u in Lu,Nu;
 assert(Lz:length z=w)by(apply repeat_length);assert(Nz:number z=0)by(apply same_zero);
 pose proof(@located_size _ _ _ X)as Cx;pose proof(@located_size _ _ _ Y)as Cy;rewrite length_map in Cx,Cy.
 assert(Good:Forall2(RadixRAMCursor.valid w rs)[(p,z);(q,u)][(0,x);(1,y)])by(do 2(constructor;[unfold RadixRAMCursor.valid;cbn[fst snd];repeat split;auto;lia|]);constructor).
 set(total:=nodes(raw_node x)+nodes(raw_node y));assert(L:length(RadixRAMCursor.tokens[(0,x);(1,y)])=total)by(unfold RadixRAMCursor.tokens,total;cbn[flat_map fst snd];rewrite app_nil_r,length_app,!RadixRAMContract.length_annotated;reflexivity).
 destruct(@RadixRAMCursor.drain unit w rs t Reg Width ltac:(lia)total [(p,z);(q,u)][(0,x);(1,y)](var tt)Good L)as(es&n&P&D&F&Bound).
 set(ret:=@c U Wrap[word z;word z;o]);pose proof(@RadixBackendWire.transferred _ _ _ _ installed(fun _:unit=>ret)RadixRAMCursor.pos pos RadixRAMCursor.table table(fun _=>eq_refl)cursor_rules _ _ _ _ P)as Run.
 unfold RadixRAMCursor.next,RadixRAMCursor.collected,graft in Run;cbn[RadixRAMCursor.stack place sub_graph rename sub_term map]in Run;rewrite !curword,!curstore,!curcells in Run;
 change(RadixBackendWire.path pos table(drain(store t)(task(word p)(word z)(task(word q)(word u)todo))ret)n n(collected(store t)(cells es)ret))in Run.
 exists(pi_record w::es),(1+((1+2*length p)+(1+(n+1))));split.
 - eapply RadixBackendWire.link with(h:=template p true(c Two[store t;word q;o]));[fire|];eapply RadixBackendWire.link;[apply generate|];unfold five;rewrite Lp;
   eapply RadixBackendWire.link with(h:=drain(store t)(task(word p)(word z)(task(word q)(word u)todo))ret);[fire|];eapply RadixBackendWire.link;[exact Run|fire].
 - split;[cbn[map Streaming.annotate ClosedTarget.under];rewrite pi_read,D;unfold RadixRAMCursor.tokens;cbn[flat_map fst snd];now rewrite app_nil_r|];split;[constructor;[split;apply repeat_length|exact F]|unfold total in Bound;lia]. Qed.
Print Assumptions virtual_product.
Inductive recipe:Set:=At(p:list bool)|Pair(p q:list bool)|Reserved(gauge:list bool).
Definition packet {U:Set} d:term label U:=match d with At p=>leafg p|Pair p q=>productg p q|Reserved p=>marker p end.
Inductive describes w rs:recipe->ClosedTarget.tree->Prop:=
 |Placed p x:length p=w->placed(map RadixBackendIndexed.decoded rs)(number p)(raw_node x)->describes w rs(At p)x
 |ProductOf p q x y:length p=w->length q=w->placed(map RadixBackendIndexed.decoded rs)(number p)(raw_node x)->placed(map RadixBackendIndexed.decoded rs)(number q)(raw_node y)->describes w rs(Pair p q)(ClosedTarget.node ClosedTarget.prod_tag x y)
 |Fresh p:length p=w->describes w rs(Reserved p)(ClosedTarget.symbol 0).
Theorem materialize {U:Set} w rs t a x(o:term label U):RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length rs+1<2^w->0<w->describes w rs a x->
 exists es d,RadixBackendWire.path pos table(make(store t)(packet a)o)d d(done_ t es o) /\map RadixRAMCursor.observe es=Streaming.annotate 0 x /\Forall(RadixBackendIndexed.uniform w)es /\length es=ClosedTarget.size x /\
 d<=(ClosedTarget.size x+1)*(38*w+64).
Proof. intros Reg Width Cap Wp Desc;destruct Desc as[p x L P|p q x y L M P Q|p L].
 - destruct(@leaf U w rs t p x o Reg Width ltac:(lia)L P)as(es&d&Run&D&F&Cst);exists es,d;split;[exact Run|];split;[exact D|];split;[exact F|];apply(f_equal(@length _))in D;rewrite length_map,RadixRAMContract.length_annotated,RadixOrdinaryRecords.tree_count in D;rewrite RadixOrdinaryRecords.tree_count in Cst;split;[exact D|nia].
 - destruct(@virtual_product U w rs t p q x y o Reg Width Cap Wp L M P Q)as(es&d&Run&D&F&Cst);exists es,d;split;[exact Run|];split;[exact D|];split;[exact F|];apply(f_equal(@length _))in D;rewrite length_map,RadixRAMContract.length_annotated,RadixOrdinaryRecords.tree_count in D;rewrite !RadixOrdinaryRecords.tree_count in Cst;split;[exact D|cbn[ClosedTarget.size];nia].
 - destruct(@singleton_marker U w t p o L)as[Make[D F]];exists[marker_record w],(1+((1+2*length p)+1));split;[exact Make|];split;[exact D|];split;[exact F|];split;[reflexivity|cbn[ClosedTarget.size];lia]. Qed.
Print Assumptions materialize.
