From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts SparseViewNames RadixGatherReads RadixScatterNextMultiPiece RadixScatterNextGeometry.
From PTSrk.ExplicitPTS.research Require RadixReplyRows RadixReplyValues RadixGatherPorts RadixReplyTraversal RadixOpenPorts
 RadixScatterNextLinearTrace RadixOperandScalar RadixScatterNextDonor RadixScatterNextProbe RadixScatterNextAffinePorts RadixScatterNextGeoPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module D:=RadixScatterNextDonor. Module Q:=RadixScatterNextProbe. Module G:=RadixScatterNextGeoPorts.
Inductive cmd:Set:=UseGeometry(tag:bool)|Count(carry:bool)|Save(b plus:bool)|Homes|UseHome(tag:bool)|UseParent(tag:bool)
 |Slot|UseLeft|UseRight|Emitted.
Inductive symbol:Set:=Main(s:Q.symbol)|Geo(c:G.cmd)|Cmd(c:cmd).
Definition sort s:=Main(Q.sort s).
Definition geom s:=match s with G.Sort a=>sort a|G.Cmd c=>Geo c end.
Definition decode s:=match s with Main(Q.Old(D.Sort a))=>Some(G.Sort a)|Geo c=>Some(G.Cmd c)|_=>None end.
Definition positive s:=match s with Main a=>Q.positive a|Geo c=>G.positive(G.Cmd c)|Cmd Slot|Cmd Emitted|Cmd Homes=>true|_=>false end.
Definition arity s:=match s with Main a=>Q.arity a|Geo c=>G.arity(G.Cmd c)|Cmd(UseGeometry _)|Cmd Homes=>3
 |Cmd(UseHome _)=>16|Cmd(UseParent _)=>17|Cmd UseLeft=>11|Cmd UseRight=>8|Cmd Emitted=>11|_=>1 end.
Definition v:=@var symbol nat.
Definition bus {A:Set} c(ws:list(term symbol A)):=node(Cmd c)ws.
Definition donor {A:Set} c(ws:list(term symbol A)):=node(Main(Q.Old(D.Cmd c)))ws.
Definition ask {A:Set} c(ws:list(term symbol A)):=node(Main(Q.Cmd c))ws.
Definition code {A:Set} c(ws:list(term symbol A)):=node(Main(Q.Code c))ws.
Definition z {A:Set}:term symbol A:=node(sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(t:term symbol A):=node(sort(RadixPorts.Digit b))[t].
Definition alg x y:=match decode x,decode y with Some a,Some b=>option_map(place geom)(G.table a b)|_,_=>None end.
Definition extra(x:symbol)(y:cmd):option(graph symbol nat):=match x,y with
 |Main(Q.Old(D.Sort(RadixPorts.Digit b))),Count c=>Some(equation(v 0)(bus(Count(b && c))[bus(Save b(xorb b c))[v 1]]))
 |Main(Q.Old(D.Sort RadixPorts.EndKey)),Count _=>Some(equation(bus Homes[z;z;z])(v 0))
 |Cmd Homes,Save b p=>Some(equation(bus Homes[bit b(v 0);bit b(v 1);bit p(v 2)])(v 3))
 |Geo G.Ready,UseGeometry tag=>Some(equation(v 14)(bus(Count true)[bus (UseHome tag)[v 0;v 1;v 2;v 3;v 4;v 5;v 6;v 7;v 8;v 9;v 10;v 11;v 12;v 13;v 15;v 16]]))
 |Cmd Homes,UseHome tag=>Some(equation(v 7)(donor D.Glue[v 8;bus (UseParent tag)[v 0;v 1;v 2;v 3;v 4;v 5;v 6;v 9;v 10;v 11;v 12;v 13;v 14;v 15;v 16;v 17;v 18]]))
 |Main(Q.Old(D.Cmd D.Glued)),UseParent tag=>Some(equation(v 8)(ask Q.Low[v 16;code(RadixScatterNextAffinePorts.Head true)[];ask Q.StartHigh[v 10;v 12;v 13;v 7;bit false(v 1);bus UseLeft[v 4;v 5;v 6;v 9;v 11;v 14;v 15;v 2;v 3;bus Slot[bit tag(v 0)];v 17]]]))
 |Main(Q.Cmd Q.Done),UseLeft=>Some(equation(v 7)(ask Q.Low[v 1;code(RadixScatterNextAffinePorts.Head true)[];ask Q.StartHigh[v 8;v 9;v 10;v 0;bit true(v 11);bus UseRight[v 4;v 5;v 6;v 12;v 13;v 2;v 3;v 14]]]))
 |Main(Q.Cmd Q.Done),UseRight=>Some(equation(bus Emitted[v 4;v 5;v 6;v 0;v 1;v 7;v 8;v 9;v 2;v 10;v 3])(v 11))
 |_,_=>None end.
Definition table x y:=match y with Cmd c=>extra x c|Main b=>match x with Main a=>option_map(place Main)(Q.table a b)|_=>None end|Geo _=>alg x y end.
Lemma geo_pol s:positive(geom s)=G.positive s. Proof. destruct s;reflexivity. Qed.
Lemma geo_arity s:arity(geom s)=G.arity s. Proof. destruct s;reflexivity. Qed.
Lemma decode_geo s:decode(geom s)=Some s. Proof. destruct s;reflexivity. Qed.
Lemma geo_decode s a:decode s=Some a->geom a=s.
Proof. destruct s as[[[t|b]|b|b]|b|b];try discriminate;intro E;inversion E;reflexivity. Qed.
Lemma geo_hit a b rhs:G.table a b=Some rhs->table(geom a)(geom b)=Some(place geom rhs).
Proof.
 destruct b as[b|b].
 - destruct a as[a|a].
   + destruct a,b;repeat match goal with b:bool|-_=>destruct b end;try discriminate;intros E;inversion E;subst;reflexivity.
   + destruct a,b;discriminate.
 - intro E;change(alg(geom a)(geom(G.Cmd b))=Some(place geom rhs));unfold alg;rewrite !decode_geo,E;reflexivity.
Qed.
Definition good p n rhs:=intact positive arity p n rhs /\ size rhs<=15.
Lemma copied {X:Set}(i:X->symbol)(pol:X->bool)(ar:X->nat)(src:X->X->option(graph@{Set Set Set Set} X nat))bound
 (Pol:forall s,positive(i s)=pol s)(Ar:forall s,arity(i s)=ar s)(Sig:rules_well_formed pol ar src bound):bound<=15->
 forall x y g,option_map(place i)(src x y)=Some g->good(i x)(i y)g.
Proof. intros B x y g E;split;[eapply inherit;eauto|];destruct(src x y)as[r|]eqn:R;try discriminate;inversion E;rewrite regraph_size;destruct(Sig _ _ _ R)as(_&_&_&_&_&H);lia. Qed.
Lemma geo_side x y g:alg x y=Some g->good x y g.
Proof. unfold alg;destruct(decode x)eqn:X,(decode y)eqn:Y;try discriminate;intro E;rewrite <-(geo_decode _ X),<-(geo_decode _ Y);exact(@copied _ geom _ _ _ _ geo_pol geo_arity G.signature ltac:(lia) _ _ _ E). Qed.
Definition checked p c:=match extra p c with None=>true|Some g=>positive p && negb(positive(Cmd c)) && conserved(free_names g)(seq 0(arity p+arity(Cmd c))) && bound_ok g && graph_arity arity g && (size g<=?15)end.
Lemma extra_rules p c:checked p c=true.
Proof. destruct p as[[[a|a]|a|a]|a|a],c;try destruct a;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 15.
Proof. intros x y g E;assert(Good:good x y g).
 { destruct y as[b|b|c];[destruct x as[a|a|a];try discriminate;eapply(@copied _ Main _ _ _ _ (fun _=>eq_refl)(fun _=>eq_refl)Q.signature);[lia|exact E]|apply geo_side,E|].
   pose proof(extra_rules x c)as H;unfold checked in H;change(extra x c=Some g)in E;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
   destruct H as [[[[[Pol N] Fd] B] A] L];unfold good,intact;repeat split;auto using conservation,internal_ok. } unfold good,intact in Good;tauto. Qed.
Definition word {A:Set} bs:=rename sort(@RadixPorts.bits A bs).
Definition single {A:Set}(xy:cursor bytes):term symbol A:=node(sort RadixPorts.Single)[word(fst xy);word(snd xy)].
Definition script {A:Set} row:=rename Main(@Q.script_leaf A row).
Local Abbreviation line:=(RadixScatterNextLinearTrace.line positive table).
Lemma sub_word {A B:Set}(t:A->term symbol B)bs:sub_term t(word bs)=word bs.
Proof. induction bs;[reflexivity|change(bit a(sub_term t(word bs))=bit a(word bs));now rewrite IHbs]. Qed.
Lemma main_word {A:Set} bs:rename Main(@Q.word A bs)=word bs.
Proof. unfold Q.word;rewrite rename_twice;reflexivity. Qed.
Lemma geo_word {A:Set} bs:rename geom(@G.word A bs)=word bs.
Proof. unfold G.word;rewrite rename_twice;reflexivity. Qed.
Lemma sub_script {A B:Set}(t:A->term symbol B) r:sub_term t(script r)=script r.
Proof. unfold script,Q.script_leaf;rewrite !RadixOpenPorts.lit_term;apply RadixReplyTraversal.sub_material. Qed.
Definition begin_geo {A:Set} tag f k p b id(o:term symbol A):=equation(word(RadixScatterNextSeams.mask k f))(node(Geo(G.Read tag initial))[word(digits f(2^(k-1)));word(digits f p);word(digits f b);word(digits f id);o]).
Lemma geo_run {A:Set} tag f k p b id(o:term symbol A):0<k<=f->p<2^f->b<2^f->id<2^f->(tag=true->b=p/2^k)->
 line(begin_geo tag f k p b id o)(6*f+5)(equation(node(Geo G.Ready)(map(fun r=>word(expected tag f k p b id r))regs))o).
Proof. intros K P B I E;pose proof(@G.coordinates unit tag f k p b id(var tt)K P B I E)as Run.
 pose proof(@RadixScatterNextLinearTrace.install _ _ unit A geom G.positive positive G.table table geo_pol geo_hit(fun _=>o)_ _ _ Run)as R.
 cbn [graft place sub_graph G.start G.stop G.bus rename sub_term map]in R;rewrite !geo_word,!sub_word in R.
 change (line(begin_geo tag f k p b id o)(6*f+5)(equation(node(Geo G.Ready)
 (map (sub_term(fun _:unit=>o))(map(rename geom)(map(fun r=>G.word(expected tag f k p b id r))regs))))o))in R.
 rewrite !map_map in R;erewrite map_ext in R;[exact R|];intro x;rewrite geo_word,sub_word;reflexivity. Qed.
Lemma home_count {A:Set} bs:forall car(o:term symbol A),
 line(equation(word bs)(bus(Count car)[o]))(2*length bs+1)
 (equation(bus Homes[word bs;word bs;word(digits(length bs)(number bs+Nat.b2n car))])o).
Proof. induction bs as[|b bs IH];intros;[apply RadixScatterNextLinearTrace.once;reflexivity|].
 cbn [length number];rewrite inc_word;replace(2*S(length bs)+1)with(S((2*length bs+1)+1))by lia.
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply(IH(b && car)(bus(Save b(xorb b car))[o]))|apply RadixScatterNextLinearTrace.once;reflexivity]. Qed.
Lemma glue {A:Set} ls gs(o:term symbol A):line(equation(word ls)(donor D.Glue[word gs;o]))(2*length ls+1)
 (equation(donor D.Glued[word(ls++gs)])o).
Proof. pose proof(@RadixScatterNextLinearTrace.install _ _ unit A Main Q.positive positive Q.table table (fun _=>eq_refl)
 (fun p n g E=>f_equal(option_map(place Main))E)(fun _=>o)_ _ _ (@Q.glued unit ls gs(var tt)))as H.
 cbn [graft place sub_graph Q.common rename sub_term map]in H;now rewrite !main_word,!sub_word in H. Qed.
Definition begin_probe {A:Set} f g c p e id blk hs(o:term symbol A):=equation(word(digits f id))(ask Q.Low[word(digits f c);code(RadixScatterNextAffinePorts.Head true)[];
 ask Q.StartHigh[word(digits f blk);word(digits f p);word(digits f e);word(digits f g);word hs;o]]).
Definition end_probe {A:Set} f g c p e id blk hs(o:term symbol A):=equation(ask Q.Done[word(digits f g);word(digits f c);single(Q.pair f g p hs);
 script(RadixScatterNextAffineRows.component f p e c id blk false 0 0 0)])o.
Lemma probe {A:Set} f g c p e id blk hs(o:term symbol A):
 line(begin_probe f g c p e id blk hs o)(12*f+13)(end_probe f g c p e id blk hs o).
Proof. pose proof(@RadixScatterNextLinearTrace.install _ _ unit A Main Q.positive positive Q.table table (fun _=>eq_refl)
 (fun p n g E=>f_equal(option_map(place Main))E)(fun _=>o)_ _ _ (@Q.emit unit f g c p e id blk hs(var tt)))as H.
 cbn [graft place sub_graph Q.input Q.output Q.bus Q.code Q.single rename sub_term map]in H;rewrite !main_word,!sub_word in H.
 fold (@script unit(RadixScatterNextAffineRows.component f p e c id blk false 0 0 0))in H;rewrite sub_script in H;exact H. Qed.
Definition lo_site tag f k p b:=off tag f k p b.
Definition child_point (tag:bool) f k p b id (right:bool):=let w:=2^(k-1)in
 Point(if tag then S id else 0)(lo_site tag f k p b+if right then w else 0)
 (if tag then id else 0)(if tag then 2*b+if right then 1 else 0 else 0).
Definition par_site tag p b id:=if tag:bool then Window id b else Original p.
Definition begin_parent {A:Set} tag f k p b id h i c(o:term symbol A):=begin_geo tag f k p b id(bus(UseGeometry tag)[word(digits h i);word(digits f c);o]).
Definition packet {A:Set} f h i x:term symbol A:=single(Q.pair f(group x)(offset x)(digits h i)).
Definition program {A:Set} f c w x:term symbol A:=script(alu_row f c w x None).
Definition done_parent {A:Set} tag f k p b id h i c(o:term symbol A):=let w:=2^(k-1)in let l:=child_point tag f k p b id false in let r:=child_point tag f k p b id true in
 equation(bus Emitted[word(RadixScatterNextSeams.mask k f);word(digits f w);word(digits f id);word(digits f(group l));word(digits f c);word(digits h(S i));bus Slot[word(RadixLevelGather.bits f(par_site tag p b id))];
 packet f(S h)(2*i)l;packet f(S h)(S(2*i))r;program f c w l;program f c w r])o.
Lemma home {A:Set} h i(o:term symbol A):i<2^h->line(equation(word(digits h i))(bus(Count true)[o]))(2*h+1)
 (equation(bus Homes[word(digits h i);word(digits h i);word(digits h(S i))])o).
Proof. intro Fit;pose proof(@home_count A(digits h i)true o)as H;rewrite digits_length,digits_number in H by assumption;
 change(Nat.b2n true)with 1 in H;rewrite (Nat.add_1_r i)in H;exact H. Qed.
Lemma glue_fields {A:Set} f x y(o:term symbol A):line(equation(word(digits f x))(donor D.Glue[word(digits f y);o]))(2*f+1)
 (equation(donor D.Glued[word(digits f x++digits f y)])o).
Proof. pose proof(@glue A (digits f x)(digits f y)o)as H;now rewrite digits_length in H. Qed.
Lemma left_home h i:digits(S h)(2*i)=false::digits h i.
Proof. exact(RadixOperandScalar.digits_bit h false i). Qed.
Lemma right_home h i:digits(S h)(S(2*i))=true::digits h i.
Proof. exact(RadixOperandScalar.digits_bit h true i). Qed.
Definition fin {A:Set} tag f k p b id h i c(o:term symbol A):=
 let w:=2^(k-1)in let pos:=off tag f k p b in let g:=if tag then S id else 0 in let fk:=if tag then id else 0 in
 let bk:=if tag then 2*b else 0 in let bk':=if tag then S(2*b)else 0 in
 let hlo:=false::digits h i in let hhi:=true::digits h i in
 equation(bus Emitted[word(RadixScatterNextSeams.mask k f);word(digits f w);word(digits f id);word(digits f g);word(digits f c);word(digits h(S i));
 bus Slot[word(tag::digits f(if tag then id else p)++digits f(if tag then b else 0))];
 single(Q.pair f g pos hlo);single(Q.pair f g(pos+w)hhi);
 script(RadixScatterNextAffineRows.component f pos(pos+w)c fk bk false 0 0 0);
 script(RadixScatterNextAffineRows.component f(pos+w)(pos+2*w)c fk bk' false 0 0 0)])o.
Lemma final_readback {A:Set} tag f k p b id h i c(o:term symbol A):fin tag f k p b id h i c o=done_parent tag f k p b id h i c o.
Proof. unfold fin,done_parent,packet,program,child_point,par_site,lo_site,alu_row;destruct tag;
 cbn [group offset fallback_id fallback_block RadixLevelGather.bits];rewrite !Nat.add_0_r,?Nat.add_1_r,left_home,right_home;
 replace(off true f k p b+2*2^(k-1))with(off true f k p b+2^(k-1)+2^(k-1))by lia ||
 replace(off false f k p b+2*2^(k-1))with(off false f k p b+2^(k-1)+2^(k-1))by lia;try reflexivity.
 replace(off false f k p b+2*2^(k-1))with(off false f k p b+2^(k-1)+2^(k-1))by lia;reflexivity. Qed.
Theorem parent_row {A:Set} tag f k p b id h i c(o:term symbol A):0<k<=f->p<2^f->b<2^f->id<2^f->(tag=true->b=p/2^k)->i<2^h->
 line(begin_parent tag f k p b id h i c o)(32*f+2*h+38)(done_parent tag f k p b id h i c o).
Proof. intros K P B I Eq Home;rewrite <-final_readback.
 replace(32*f+2*h+38)with((6*f+5)+S((2*h+1)+S((2*f+1)+S((12*f+13)+S((12*f+13)+1)))))by lia.
 eapply RadixScatterNextLinearTrace.join;[apply (@geo_run A tag f k p b id (bus(UseGeometry tag)[word(digits h i);word(digits f c);o]));assumption|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply home;assumption|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply glue_fields|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply(@probe A f (if tag then S id else 0) c (off tag f k p b) ((off tag f k p b)+(2^(k-1))) (if tag then id else 0) (if tag then 2*b else 0)(false::digits h i))|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply(@probe A f (if tag then S id else 0) c ((off tag f k p b)+(2^(k-1))) ((off tag f k p b)+2*(2^(k-1))) (if tag then id else 0) (if tag then S(2*b)else 0)(true::digits h i))|].
 apply RadixScatterNextLinearTrace.once;reflexivity.
Qed.
Print Assumptions signature.
Print Assumptions parent_row.
Lemma points tag f j p b id side:child_point tag f(S j)p b id side=locate(2^j)(child(2^j)(par_site tag p b id)side).
Proof. unfold child_point,par_site,lo_site,off;replace(S j-1)with j by lia;destruct tag,side;cbn [child locate];f_equal;rewrite ?Nat.pow_succ_r';nia. Qed.
Lemma real_packet {A:Set} f h i x:group x<2^f->offset x<2^f->
 @packet A f h i x=single(RadixGatherPorts.private(keywidth f)(group_cmp f)(RadixScatterNextInputs.tag_field(keywidth f))(column_value f)(request f h(group x)(offset x)i)).
Proof. intros G P;unfold packet;rewrite Q.private_probe by assumption;reflexivity. Qed.
Print Assumptions points.
