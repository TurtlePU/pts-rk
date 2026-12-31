From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts SparseSeams SparseViewNames
 RadixScatterNextResolve RadixScatterNextAtlasStream RadixScatterNextMultiPiece RadixScatterNextGeometry.
From PTSrk.ExplicitPTS.research Require RadixScatterNextEmit RadixScatterNextDonor RadixScatterNextAffineRows RadixScatterNextLinearTrace RadixScatterNextSeams.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module E:=RadixScatterNextEmit. Module D:=RadixScatterNextDonor.
Inductive cmd:Set:=Raw|Start|DS|GetD|ReadD|MadeD|Clear|Cleared|NextD|KeepD|DoneD|AfterD|PS|GetP|ReadP|MadeP|ClearG|NextP|KeepP|DoneP|AfterP|Banks
 |Tagged|Source|Parent(window:bool).
Inductive symbol:Set:=Old(a:E.symbol)|Cmd(c:cmd).
Definition sort s:=Old(E.sort s).
Definition positive s:=match s with Old a=>E.positive a|Cmd Raw|Cmd DoneD|Cmd Cleared|Cmd DoneP|Cmd Banks|Cmd Tagged|Cmd Source|Cmd(Parent _)=>true|_=>false end.
Definition arity s:=match s with Old a=>E.arity a|Cmd Raw=>9|Cmd Start|Cmd Clear=>1|Cmd KeepD|Cmd DS|Cmd MadeD|Cmd DoneD|Cmd Tagged|Cmd(Parent _)=>2
 |Cmd ReadD=>4|Cmd GetD|Cmd Source|Cmd NextD=>3|Cmd Cleared=>0|Cmd AfterD=>8|Cmd PS|Cmd AfterP=>5|Cmd GetP=>6|Cmd ReadP|Cmd DoneP=>7
 |Cmd MadeP=>2|Cmd ClearG=>7|Cmd NextP=>6|Cmd KeepP=>6|Cmd Banks=>11 end.
Definition v:=@var symbol nat.
Definition bus {A:Set} c(ws:list(term symbol A)):=node(Cmd c)ws.
Definition donor {A:Set} c(ws:list(term symbol A)):=node(Old(E.Main(E.Q.Old(D.Cmd c))))ws.
Definition geo {A:Set} c(ws:list(term symbol A)):=node(Old(E.Geo c))ws.
Definition child {A:Set} c(ws:list(term symbol A)):=node(Old(E.Cmd c))ws.
Definition z {A:Set}:term symbol A:=node(sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(t:term symbol A):=node(sort(RadixPorts.Digit b))[t].
Definition cell {A:Set}(head tail:term symbol A):=node(sort RadixPorts.Branch)[head;tail].
Definition extra(x:symbol)(y:cmd):option(graph symbol nat):=match x,y with
 |Cmd Raw,Start=>Some(equation(v 0)(bus DS[v 2;bus AfterD[v 1;v 3;v 4;v 5;v 6;v 7;v 8;v 9]]))
 |Old(E.Main(E.Q.Old(D.Sort RadixPorts.Branch))),DS=>Some(equation(v 0)(bus GetD[v 1;v 2;v 3]))
 |Old(E.Main(E.Q.Old(D.Sort RadixPorts.EndKey))),DS=>Some(equation(bus DoneD[v 0;z])(v 1))
 |Cmd Tagged,GetD=>Some(equation(v 1)(bus ReadD[v 0;v 2;v 3;v 4]))
 |Cmd Source,ReadD=>Some(equation(v 2)(donor D.Clip[v 5;donor D.StartZip[v 0;v 1;v 3;bus MadeD[v 4;v 6]]]))
 |Old(E.Main(E.Q.Old(D.Cmd D.Donor))),MadeD=>Some(equation(v 0)(bus Clear[bus NextD[v 3;v 1;bus KeepD[v 2;v 4]]]))
 |Cmd Cleared,NextD=>Some(equation(v 0)(bus DS[v 1;v 2]))
 |Cmd DoneD,KeepD=>Some(equation(bus DoneD[v 0;cell(v 2)(v 1)])(v 3))
 |Cmd DoneD,AfterD=>Some(equation(v 2)(bus PS[v 3;v 4;v 5;v 0;bus AfterP[v 1;v 6;v 7;v 8;v 9]]))
 |Old(E.Main(E.Q.Old(D.Sort RadixPorts.Branch))),PS=>Some(equation(v 0)(bus GetP[v 1;v 2;v 3;v 4;v 5;v 6]))
 |Old(E.Main(E.Q.Old(D.Sort RadixPorts.EndKey))),PS=>Some(equation(bus DoneP[v 0;v 1;v 2;v 3;z;z;z])(v 4))
 |Cmd Tagged,GetP=>Some(equation(v 1)(bus ReadP[v 0;v 2;v 3;v 4;v 5;v 6;v 7]))
 |Cmd(Parent tag),ReadP=>Some(equation(v 4)(geo(E.G.Read tag initial)[v 5;v 0;v 1;v 2;child(E.UseGeometry tag)[v 6;v 7;bus MadeP[v 3;v 8]]]))
 |Old(E.Cmd E.Emitted),MadeP=>Some(equation(v 2)(bus Clear[bus ClearG[v 3;v 11;v 0;v 1;v 5;v 4;bus KeepP[v 6;v 7;v 8;v 9;v 10;v 12]]]))
 |Cmd Cleared,ClearG=>Some(equation(v 0)(bus Clear[bus NextP[v 1;v 2;v 3;v 4;v 5;v 6]]))
 |Cmd Cleared,NextP=>Some(equation(v 0)(bus PS[v 1;v 2;v 3;v 4;v 5]))
 |Cmd DoneP,KeepP=>Some(equation(bus DoneP[v 0;v 1;v 2;v 3;cell(v 7)(v 4);cell(v 8)(cell(v 9)(v 5));cell(v 10)(cell(v 11)(v 6))])(v 12))
 |Cmd DoneP,AfterP=>Some(equation(bus Banks[v 7;v 4;v 5;v 6;v 8;v 9;v 10;v 0;v 1;v 2;v 3])(v 11))
 |Old(E.Main(E.Q.Old(D.Sort(RadixPorts.Digit _)))),Clear=>Some(equation(v 0)(bus Clear[v 1]))
 |Old(E.Main(E.Q.Old(D.Sort RadixPorts.EndKey))),Clear=>Some(equation(bus Cleared[])(v 0))
 |_,_=>None end.
Definition table x y:=match y with Cmd c=>extra x c|Old b=>match x with Old a=>option_map(place Old)(E.table a b)|_=>None end end.
Definition checked p c:=match extra p c with None=>true|Some g=>positive p && negb(positive(Cmd c)) && conserved(free_names g)(seq 0(arity p+arity(Cmd c))) && bound_ok g && graph_arity arity g && (size g<=?15)end.
Lemma extra_rules p c:checked p c=true.
Proof. destruct p as[[[[s|j]|j|j]|j|j]|j],c;try destruct s;try destruct j;try reflexivity;
 repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 15.
Proof. intros x y g E;destruct y as[b|c];[destruct x as[a|a];try discriminate|].
 - assert(Hit:intact positive arity(Old a)(Old b)g)by(eapply(@inherit _ _ Old E.positive positive E.arity arity E.table 15 a b g (fun _=>eq_refl)(fun _=>eq_refl)E.signature);exact E).
   change(option_map(place Old)(E.table a b)=Some g)in E;destruct(E.table a b)as[r|]eqn:R;try discriminate;inversion E;subst;unfold intact in Hit;rewrite regraph_size;destruct(@E.signature _ _ _ R)as(_&_&_&_&_&Size);intuition lia.
 - pose proof(extra_rules x c)as H;unfold checked in H;change(extra x c=Some g)in E;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
   destruct H as [[[[[Pol N] Fd] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition di a:=Old(E.Main(E.Q.Old a)).
Lemma d_hit p n g:D.table p n=Some g->table(di p)(di n)=Some(place di g).
Proof. intro H;change(option_map(place Old)(option_map(place E.Main)(option_map(place E.Q.Old)(D.table p n)))=Some(place di g));rewrite H;cbn [option_map];now rewrite !place_twice. Qed.
Definition word {A:Set} bs:=rename sort(@RadixPorts.bits A bs).
Local Abbreviation line:=(RadixScatterNextLinearTrace.line positive table).
Lemma sub_word {A B:Set}(t:A->term symbol B)bs:sub_term t(word bs)=word bs.
Proof. induction bs;[reflexivity|change(bit a(sub_term t(word bs))=bit a(word bs));now rewrite IHbs]. Qed.
Lemma eword {A:Set} bs:rename Old(@E.word A bs)=word bs.
Proof. unfold E.word;rewrite rename_twice;reflexivity. Qed.
Lemma dword {A:Set} bs:rename di(@D.word A bs)=word bs.
Proof. unfold D.word;rewrite rename_twice;reflexivity. Qed.
Definition single {A:Set}(xy:cursor bytes):term symbol A:=node(sort RadixPorts.Single)[word(fst xy);word(snd xy)].
Definition script {A:Set} r:=rename Old(@E.script A r).
Lemma sub_script {A B:Set}(t:A->term symbol B) r:sub_term t(script r)=script r.
Proof. unfold script,E.script,E.Q.script_leaf;rewrite !RadixOpenPorts.lit_term;apply RadixReplyTraversal.sub_material. Qed.
Lemma clear_count {A:Set} f n(o:term symbol A):line(equation(word(digits f n))(bus Clear[o]))(S f)(equation(bus Cleared[])o).
Proof. assert(T:forall bs,line(equation(word bs)(bus Clear[o]))(S(length bs))(equation(bus Cleared[])o)).
 { induction bs;[apply RadixScatterNextLinearTrace.once;reflexivity|eapply RadixScatterNextLinearTrace.fire;[reflexivity|exact IHbs]]. }
 specialize(T(digits f n));now rewrite digits_length in T. Qed.
Definition source_start {A:Set} f g c d(o:term symbol A):=equation(word(digits f(source d)))(donor D.Clip[word(digits f c);donor D.StartZip[word(digits f(lower d));word(digits f(upper d));word(digits f g);o]]).
Lemma one_source {A:Set} f g c d(o:term symbol A):c<2^f->source d<2^f->
 line(source_start f g c d o)(11*f+11)(equation(donor D.Donor[word(digits f g);word(digits f c);single(D.pair f g c d)])o).
Proof. intros C S;pose proof(@RadixScatterNextLinearTrace.install _ _ unit A di D.positive positive D.table table(fun _=>eq_refl)d_hit(fun _=>o)_ _ _ (@D.emit unit f g c d(var tt)C S))as H.
 cbn [graft place sub_graph D.input D.receipt D.bus D.single rename sub_term map]in H;now rewrite !dword,!sub_word in H. Qed.
Record position:Set:=At{tag:bool;pos:nat;block:nat;id:nat}.
Definition good f k a:=pos a<2^f /\ block a<2^f /\ id a<2^f /\ (tag a=true->block a=pos a/2^k).
Definition site a:=E.par_site(tag a)(pos a)(block a)(id a).
Definition loc f k a side:=E.child_point(tag a)f k(pos a)(block a)(id a)side.
Definition slot {A:Set} f a:=child E.Slot[@word A(RadixLevelGather.bits f(site a))].
Definition pkt {A:Set} f h i x:term symbol A:=single(E.Q.pair f(group x)(offset x)(digits h i)).
Definition program {A:Set} f c w x:term symbol A:=script(alu_row f c w x None).
Definition mask k f:=RadixScatterNextSeams.mask k f.
Definition parent_start {A:Set} k f h c a i(o:term symbol A):=equation(word(mask k f))(geo(E.G.Read(tag a)initial)[word(digits f(2^(k-1)));word(digits f(pos a));word(digits f(block a));word(digits f(id a));
 child(E.UseGeometry(tag a))[word(digits h i);word(digits f c);o]]).
Definition parent_end {A:Set} k f h c a i(o:term symbol A):=let w:=2^(k-1)in let l:=loc f k a false in let r:=loc f k a true in
 equation(child E.Emitted[word(mask k f);word(digits f w);word(digits f(id a));word(digits f(group l));word(digits f c);word(digits h(S i));slot f a;
 pkt f(S h)(2*i)l;pkt f(S h)(S(2*i))r;program f c w l;program f c w r])o.
Lemma one_parent {A:Set} k f h c a i(o:term symbol A):0<k<=f->good f k a->i<2^h->
 line(parent_start k f h c a i o)(32*f+2*h+38)(parent_end k f h c a i o).
Proof. intros K [P[B[I Eq]]] Home;pose proof(@RadixScatterNextLinearTrace.install _ _ unit A Old E.positive positive E.table table(fun _=>eq_refl)
 (fun p n g E=>f_equal(option_map(place Old))E)(fun _=>o)_ _ _ (@E.parent_row unit(tag a)f k(pos a)(block a)(id a)h i c(var tt)K P B I Eq Home))as T.
 cbn [graft place sub_graph E.begin_parent E.begin_geo E.done_parent E.packet E.program E.single E.bus rename sub_term map]in T;rewrite !eword,!sub_word in T.
 assert(Eall:forall r,sub_term(fun _:unit=>o)(rename Old(E.script r))=script r)by(intro r;apply sub_script).
 unfold E.program in T;rewrite !Eall in T;exact T. Qed.
Fixpoint listing {A:Set}(xs:list(term symbol A)):=match xs with []=>z|x::ys=>cell x(listing ys)end.
Definition src_row {A:Set} f(gd:nat*interval):=let '(g,d):=gd in bus Tagged[@word A(digits f g);bus Source[word(digits f(lower d));word(digits f(upper d));word(digits f(source d))]].
Definition par_row {A:Set} f a:=bus Tagged[@word A(digits f(id a));bus(Parent(tag a))[word(digits f(pos a));word(digits f(block a))]].
Definition src_packet {A:Set} f c (gd:nat*interval):=let '(g,d):=gd in @single A(D.pair f g c d).
Definition source_list {A:Set} f c xs(o:term symbol A):=equation(listing(map(src_row f)xs))(bus DS[word(digits f c);o]).
Definition source_results {A:Set} f c xs(o:term symbol A):=equation(bus DoneD[word(digits f c);listing(map(src_packet f c)xs)])o.
Theorem sources {A:Set} f c xs:c<2^f->Forall(fun gd=>source(snd gd)<2^f)xs->forall(o:term symbol A),
 line(source_list f c xs o)((12*f+18)*length xs+1)(source_results f c xs o).
Proof. intros C Fit;induction Fit as[|[g d]xs S F IH];intro o.
 - cbn [length];rewrite Nat.mul_0_r;apply RadixScatterNextLinearTrace.once;reflexivity.
 - cbn [length];replace((12*f+18)*Datatypes.S(length xs)+1)with(Datatypes.S(Datatypes.S(Datatypes.S((11*f+11)+Datatypes.S(Datatypes.S f+Datatypes.S(((12*f+18)*length xs+1)+1))))))by lia.
   do 3(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);eapply RadixScatterNextLinearTrace.join;[apply(@one_source A f g c d);assumption|].
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply clear_count|].
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply IH|apply RadixScatterNextLinearTrace.once;reflexivity].
Qed.
Definition parent_list {A:Set} k f h c i xs(o:term symbol A):=equation(listing(map(par_row f)xs))(bus PS[word(mask k f);word(digits f(2^(k-1)));word(digits h i);word(digits f c);o]).
Fixpoint probes {A:Set} k f h i xs:list(term symbol A):=match xs with []=>[]|a::tl=>pkt f(S h)(2*i)(loc f k a false)::pkt f(S h)(S(2*i))(loc f k a true)::probes k f h(S i)tl end.
Definition programs {A:Set} k f c xs:list(term symbol A):=flat_map(fun a=>[program f c(2^(k-1))(loc f k a false);program f c(2^(k-1))(loc f k a true)])xs.
Definition parent_results {A:Set} k f h c i xs(o:term symbol A):=equation(bus DoneP[word(mask k f);word(digits f(2^(k-1)));word(digits h(i+length xs));word(digits f c);
 listing(map(slot f)xs);listing(probes k f h i xs);listing(programs k f c xs)])o.
Theorem parents {A:Set} k f h c xs:0<k<=f->Forall(good f k)xs->forall i(o:term symbol A),i+length xs<=2^h->
 line(parent_list k f h c i xs o)((34*f+2*h+47)*length xs+1)(parent_results k f h c i xs o).
Proof. intros K F;induction F as[|a xs G F IH];intros i o Limit.
 - unfold parent_results;cbn[length];rewrite Nat.mul_0_r,Nat.add_0_r;apply RadixScatterNextLinearTrace.once;reflexivity.
 - cbn [length]in Limit|-*;replace((34*f+2*h+47)*S(length xs)+1)with(S(S(S((32*f+2*h+38)+S(S f+S(S f+S(((34*f+2*h+47)*length xs+1)+1)))))))by lia.
   do 3(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);eapply RadixScatterNextLinearTrace.join;[apply(@one_parent A k f h c a i);[exact K|exact G|lia]|].
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply clear_count|].
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply clear_count|].
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply(IH(S i));lia|].
   apply RadixScatterNextLinearTrace.once;unfold parent_results;cbn [length];rewrite Nat.add_succ_r;reflexivity.
Qed.
Definition raw {A:Set} k f h c ds ps:=bus Raw[@listing A(map(src_row f)ds);listing(map(par_row f)ps);word(digits f c);word(mask k f);word(digits f(2^(k-1)));word(repeat false h);
 word(repeat true h);word(repeat true h);word(repeat true f)].
Definition banks {A:Set} k f h c ds ps(o:term symbol A):=equation(bus Banks[listing(map(src_packet f c)ds);listing(map(slot f)ps);listing(probes k f h 0 ps);listing(programs k f c ps);
 word(repeat true h);word(repeat true h);word(repeat true f);word(mask k f);word(digits f(2^(k-1)));word(digits h(length ps));word(digits f c)])o.
Definition bill f h nd np:=(12*f+18)*nd+(34*f+2*h+47)*np+5.
Theorem render {A:Set} k f h c ds ps(o:term symbol A):0<k<=f->c<2^f->Forall(fun gd=>source(snd gd)<2^f)ds->Forall(good f k)ps->length ps<=2^h->
 line(equation(raw k f h c ds ps)(bus Start[o]))(bill f h(length ds)(length ps))(banks k f h c ds ps o).
Proof. intros K C Sources Parents Cap;unfold bill;replace((12*f+18)*length ds+(34*f+2*h+47)*length ps+5)with(S(((12*f+18)*length ds+1)+S(((34*f+2*h+47)*length ps+1)+1)))by lia.
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply(@sources A f c ds C Sources)|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|];rewrite <-(RadixScatterNextAtlasHost.zero_digits h).
 eapply RadixScatterNextLinearTrace.join;[apply(@parents A k f h c ps K Parents 0);exact Cap|].
 apply RadixScatterNextLinearTrace.once;reflexivity. Qed.
Print Assumptions signature.
Print Assumptions render.
