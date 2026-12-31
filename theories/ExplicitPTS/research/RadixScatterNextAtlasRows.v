From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts SparseSeams SparseViewNames
 RadixScatterNextResolve RadixScatterNextAtlasStream.
From PTSrk.ExplicitPTS.research Require RadixScatterNextEnumerate RadixScatterNextLinearTrace RadixScatterNextSeams.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module E:=RadixScatterNextEnumerate. Module F:=E.F. Module C:=F.C.
Inductive cmd:Set:=Begin|Collect|Donors|Clear|Cleared|Win|Candidates|Originals|Parents|Widths|Stride|Ready.
Inductive symbol:Set:=Old(a:E.symbol)|Cmd(c:cmd).
Definition sort s:=Old(E.sort s).
Definition positive s:=match s with Old a=>E.positive a|Cmd Ready|Cmd Cleared=>true|_=>false end.
Definition arity s:=match s with Old a=>E.arity a|Cmd Begin=>3|Cmd Collect=>6|Cmd Donors|Cmd Win=>8|Cmd Stride=>7
 |Cmd Candidates=>6|Cmd Originals=>7|Cmd Parents=>5|Cmd Widths=>5|Cmd Ready=>9|Cmd Clear=>1|Cmd Cleared=>0 end.
Definition v:=@var symbol nat.
Definition bus {A:Set} c(ws:list(term symbol A)):=node(Cmd c)ws.
Definition enc {A:Set} c(ws:list(term symbol A)):=node(Old(E.Cmd c))ws.
Definition flat {A:Set} c(ws:list(term symbol A)):=node(Old(E.Old(F.Cmd c)))ws.
Definition cut {A:Set} c(ws:list(term symbol A)):=node(Old(E.Old(F.Old(C.Cmd c))))ws.
Definition atlas_c {A:Set} c(ws:list(term symbol A)):=node(Old(E.Old(F.Old(C.Old(C.H.New c)))))ws.
Definition z {A:Set}:term symbol A:=node(sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(t:term symbol A):=node(sort(RadixPorts.Digit b))[t].
Definition cell {A:Set}(head tail:term symbol A):=node(sort RadixPorts.Branch)[head;tail].
Definition extra(x:symbol)(y:cmd):option(graph symbol nat):=match x,y with
 |Old(E.Cmd E.Seeded),Begin=>Some(equation(v 9)(atlas_c C.H.Walk[v 10;cut C.Open[v 2;bus Collect[v 0;v 1;v 3;v 4;flat F.Tagged[v 5;cut C.Source[v 6;v 7;v 8]];v 11]]]))
 |Old(E.Old(F.Old(C.Cmd C.Separated))),Collect=>Some(equation(v 2)(flat F.Walk[v 7;bus Donors[v 3;v 6;v 4;v 5;v 0;v 1;v 8;v 9]]))
 |Old(E.Old(F.Cmd F.Done)),Donors=>Some(equation(v 0)(bus Clear[bus Win[cell(v 8)(v 1);v 2;v 3;v 4;v 5;v 6;v 7;v 9]]))
 |Cmd Cleared,Win=>Some(equation(v 1)(flat F.Walk[v 2;bus Candidates[v 0;v 3;v 4;v 5;v 6;v 7]]))
 |Old(E.Old(F.Cmd F.Done)),Candidates=>Some(equation(v 0)(bus Clear[bus Originals[v 1;v 2;v 3;v 4;v 5;v 6;v 7]]))
 |Cmd Cleared,Originals=>Some(equation(v 2)(enc(E.Down false true)[enc E.Go[v 0;bus Parents[v 1;v 3;v 4;v 5;v 6]]]))
 |Old(E.Cmd E.Done),Parents=>Some(equation(v 4)(flat F.Width[bus Widths[v 0;v 1;v 2;v 3;v 5]]))
 |Old(E.Old(F.Cmd(F.Sized _))),Widths=>Some(equation(v 6)(enc E.Stride[bus Stride[v 3;v 4;v 5;v 0;v 1;v 2;v 7]]))
 |Old(E.Cmd(E.Level _)),Stride=>Some(equation(bus Ready[v 4;v 3;v 5;v 0;v 1;v 6;v 7;v 8;v 2])(v 9))
 |Old(E.Old(F.Old(C.Old(C.H.Old(C.H.P.Sort(RadixPorts.Digit _)))))),Clear=>Some(equation(v 0)(bus Clear[v 1]))
 |Old(E.Old(F.Old(C.Old(C.H.Old(C.H.P.Sort RadixPorts.EndKey))))),Clear=>Some(equation(bus Cleared[])(v 0))
 |_,_=>None end.
Definition table x y:=match y with Cmd c=>extra x c|Old b=>match x with Old a=>option_map(place Old)(E.table a b)|_=>None end end.
Definition checked p c:=match extra p c with None=>true|Some g=>positive p && negb(positive(Cmd c)) && conserved(free_names g)(seq 0(arity p+arity(Cmd c))) && bound_ok g && graph_arity arity g && (size g<=?10)end.
Lemma extra_rules p c:checked p c=true.
Proof. destruct p as[[[[[[s|j]|j|j]|j]|j]|j]|j],c;try destruct s;try destruct j;try reflexivity;
 repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 10.
Proof. intros x y g E;destruct y as[b|c];[destruct x as[a|a];try discriminate|].
 - assert(Hit:intact positive arity(Old a)(Old b)g)by(eapply(@inherit _ _ Old E.positive positive E.arity arity E.table 10 a b g (fun _=>eq_refl)(fun _=>eq_refl)E.signature);exact E).
   change(option_map(place Old)(E.table a b)=Some g)in E;destruct(E.table a b)as[r|]eqn:R;try discriminate;inversion E;subst;unfold intact in Hit;rewrite regraph_size;destruct(@E.signature _ _ _ R)as(_&_&_&_&_&Size);intuition lia.
 - pose proof(extra_rules x c)as H;unfold checked in H;change(extra x c=Some g)in E;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
   destruct H as [[[[[Pol N] Fd] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition fi s:=Old(E.Old s).
Definition ci s:=fi(F.Old s).
Lemma hit_e p n g:E.table p n=Some g->table(Old p)(Old n)=Some(place Old g).
Proof. intro H;change(option_map(place Old)(E.table p n)=Some(place Old g));now rewrite H. Qed.
Lemma hit_f p n g:F.table p n=Some g->table(fi p)(fi n)=Some(place fi g).
Proof. intro H;change(option_map(place Old)(option_map(place E.Old)(F.table p n))=Some(place fi g));rewrite H;cbn [option_map];now rewrite place_twice. Qed.
Lemma hit_c p n g:C.table p n=Some g->table(ci p)(ci n)=Some(place ci g).
Proof. intro H;change(option_map(place Old)(option_map(place E.Old)(option_map(place F.Old)(C.table p n)))=Some(place ci g));rewrite H;cbn [option_map];now rewrite !place_twice. Qed.
Definition word {A:Set} bs:=rename sort(@RadixPorts.bits A bs).
Local Abbreviation line:=(RadixScatterNextLinearTrace.line positive table).
Lemma sub_word {A B:Set}(t:A->term symbol B)bs:sub_term t(word bs)=word bs.
Proof. induction bs;[reflexivity|change(bit a(sub_term t(word bs))=bit a(word bs));now rewrite IHbs]. Qed.
Lemma eword {A:Set} bs:rename Old(@E.word A bs)=word bs.
Proof. unfold E.word;rewrite rename_twice;reflexivity. Qed.
Lemma fword {A:Set} bs:rename fi(@F.word A bs)=word bs.
Proof. unfold F.word;rewrite rename_twice;reflexivity. Qed.
Lemma cword {A:Set} bs:rename ci(@C.word A bs)=word bs.
Proof. unfold C.word;rewrite rename_twice;reflexivity. Qed.
Lemma clear_count {A:Set} f n(o:term symbol A):line(equation(word(digits f n))(bus Clear[o]))(S f)(equation(bus Cleared[])o).
Proof. assert(T:forall bs,line(equation(word bs)(bus Clear[o]))(S(length bs))(equation(bus Cleared[])o)).
 { induction bs;[apply RadixScatterNextLinearTrace.once;reflexivity|eapply RadixScatterNextLinearTrace.fire;[reflexivity|exact IHbs]]. }
 specialize(T(digits f n));now rewrite digits_length in T. Qed.
Lemma seeds {A:Set} f c(o:term symbol A):c<2^f->
 line(equation(word(digits f c))(enc(E.Seed true true)[o]))(2*f+1)
 (equation(enc E.Seeded[word(digits f c);word(digits f c);word(digits f(S c));word(digits f 0);word(digits f 1);
 word(digits f 0);word(digits f 0);word(digits f(2^f-1));word(digits f 0)])o).
Proof. intro B;pose proof(@RadixScatterNextLinearTrace.install _ _ unit A Old E.positive positive E.table table(fun _=>eq_refl)hit_e(fun _=>o)_ _ _ (@E.seeds unit f c(var tt)B))as H.
 cbn [graft place sub_graph E.bus rename sub_term map]in H;now rewrite !eword,!sub_word in H. Qed.
Lemma width {A:Set} f n(o:term symbol A):n<2^f->
 let h:=F.home_width n in line(equation(word(digits f n))(flat F.Width[o]))(2*f+1)
 (equation(flat(F.Sized(0<?n))[word(repeat false h);word(repeat true h);word(repeat true h)])o).
Proof. intro B;pose proof(@RadixScatterNextLinearTrace.install _ _ unit A fi F.positive positive F.table table(fun _=>eq_refl)hit_f(fun _=>o)_ _ _ (@F.measured_width unit f n(var tt)B))as H.
 cbn [graft place sub_graph F.sized F.bus rename sub_term map]in H;now rewrite !fword,!sub_word in H. Qed.
Lemma stride {A:Set} j f(o:term symbol A):j<f->
 line(equation(word(RadixScatterNextSeams.mask(S j)f))(enc E.Stride[o]))(2*f+1)
 (equation(enc(E.Level true)[word(RadixScatterNextSeams.mask(S j)f);word(digits f(2^j));word(repeat true f)])o).
Proof. intro J;pose proof(@RadixScatterNextLinearTrace.install _ _ unit A Old E.positive positive E.table table(fun _=>eq_refl)hit_e(fun _=>o)_ _ _ (@E.level unit j f(var tt)J))as H.
 cbn [graft place sub_graph E.bus rename sub_term map]in H;now rewrite !eword,!sub_word in H. Qed.
Definition image {X A B:Set}(i:X->symbol)(f:A->term symbol B)(t:term X A):=sub_term f(rename i t).
Lemma image_node {X A B:Set}(i:X->symbol)(f:A->term symbol B)x ts:image i f(node x ts)=node(i x)(map(image i f)ts).
Proof. unfold image;cbn [rename sub_term];rewrite map_map;reflexivity. Qed.
Fixpoint listing {A:Set}(xs:list(term symbol A)):=match xs with []=>z|x::ys=>cell x(listing ys)end.
Definition nested {A:Set}(xss:list(list(term symbol A))):=listing(map listing xss).
Definition tagged {A:Set} f i(x:term symbol A):=flat F.Tagged[word(digits f i);x].
Fixpoint tagged_rows {A:Set} f i(xss:list(list(term symbol A))):list(term symbol A):=match xss with []=>[]|xs::tl=>
 map(tagged f i)xs++tagged_rows f(S i)tl end.
Lemma flat_image {A B:Set}(g:A->term symbol B)xs:image fi g(F.listing xs)=listing(map(image fi g)xs).
Proof. induction xs;[reflexivity|change(cell(image fi g a)(image fi g(F.listing xs))=cell(image fi g a)(listing(map(image fi g)xs)));now rewrite IHxs]. Qed.
Lemma flat_nested {A B:Set}(g:A->term symbol B)xss:image fi g(F.nested xss)=nested(map(map(image fi g))xss).
Proof. unfold F.nested,nested;rewrite flat_image,!map_map;f_equal;apply map_ext;intro;apply flat_image. Qed.
Lemma tagged_image {A B:Set}(g:A->term symbol B) f i x:image fi g(F.keyed f i x)=tagged f i(image fi g x).
Proof. unfold F.keyed,F.bus,tagged;rewrite image_node;cbn[map];unfold image;now rewrite fword,sub_word. Qed.
Lemma flat_rows {A B:Set}(g:A->term symbol B) f xss:forall i,map(image fi g)(F.flattened f i xss)=tagged_rows f i(map(map(image fi g))xss).
Proof. induction xss;intros i;[reflexivity|]. cbn [F.flattened tagged_rows map];rewrite map_app,!map_map,IHxss;f_equal;apply map_ext;intro;apply tagged_image. Qed.
Lemma slots_map {X Y:Type}(g:X->Y)xss:F.slots(map(map g)xss)=F.slots xss.
Proof. induction xss;[reflexivity|change(length(map g a)+F.slots(map(map g)xss)=length a+F.slots xss);now rewrite length_map,IHxss]. Qed.
Theorem flatten {A:Set} f (xss:list(list(term@{Set Set} symbol A))) i(o:term symbol A):i+length xss<=2^f->
 line(equation(nested xss)(flat F.Walk[word(digits f i);o]))(F.charge f xss)
 (equation(flat F.Done[word(digits f(i+length xss));listing(tagged_rows f i xss)])o).
Proof. intro Fit;set(B:=option(term@{Set Set} symbol A));set(mk:=fun t:term@{Set Set} symbol A=>@var F.symbol B(Some t)).
 set(g:=fun b:B=>match b with Some t=>t|None=>o end).
 pose proof(@F.flatten B f(map(map mk)xss)i(var None)ltac:(now rewrite length_map))as T.
 pose proof(@RadixScatterNextLinearTrace.install _ _ B A fi F.positive positive F.table table(fun _=>eq_refl)hit_f g _ _ _ T)as R.
 change(line(equation(image fi g(F.nested(map(map mk)xss)))(flat F.Walk[image fi g(F.word(digits f i));o]))(F.charge f(map(map mk)xss))
 (equation(flat F.Done[image fi g(F.word(digits f(i+length(map(map mk)xss))));image fi g(F.listing(F.flattened f i(map(map mk)xss)))])o))in R.
 assert(I:map(map(image fi g))(map(map mk)xss)=xss).
 { rewrite map_map;transitivity(map(fun xs=>xs)xss);[apply map_ext;intro xs;rewrite map_map;apply map_id|apply map_id]. }
 rewrite flat_nested,flat_image,flat_rows,I,length_map in R;unfold image in R;rewrite !fword,!sub_word in R.
 unfold F.charge in R|-*;rewrite length_map,slots_map in R;exact R. Qed.
Definition rawterm {A:Set} f vs:=rename sort(@atlas_wire A f vs).
Definition donor {A:Set} f p:=cut C.Source[@word A(digits f(lower p));word(digits f(upper p));word(digits f(source p))].
Definition window {A:Set} f(p:nat*nat):=cut C.Window[@word A(digits f(fst p));word(digits f(snd p))].
Definition raw_donors {A:Set} f vs:=map(fun v=>map(@donor A f)(C.donors v))vs.
Definition raw_windows {A:Set} k f vs:=map(fun v=>map(@window A f)(C.windows k v))vs.
Lemma pure_bits {A B:Set}(t:A->term symbol B)bs:sub_term t(rename sort(RadixPorts.bits bs))=word bs.
Proof. apply sub_word. Qed.
Lemma pure_view {A B:Set}(t:A->term symbol B)f v:sub_term t(rename sort(@view_wire A f v))=rename sort(@view_wire B f v).
Proof. induction v as[|[s n]v IH];[reflexivity|]. change(cell(node(sort RadixPorts.Single)[sub_term t(word(digits f s));sub_term t(word(digits f n))])(sub_term t(rename sort(view_wire f v)))=
 cell(node(sort RadixPorts.Single)[word(digits f s);word(digits f n)])(rename sort(view_wire f v)));now rewrite !sub_word,IH. Qed.
Lemma pure_atlas {A B:Set}(t:A->term symbol B)f vs:sub_term t(@rawterm A f vs)=@rawterm B f vs.
Proof. induction vs as[|v vs IH];[reflexivity|]. change(cell(sub_term t(rename sort(view_wire f v)))(sub_term t(rawterm f vs))=cell(rename sort(view_wire f v))(rawterm f vs));now rewrite pure_view,IH. Qed.
Lemma cmap {A B:Set}(t:A->term symbol B)xs:image ci t(C.list_wire xs)=listing(map(image ci t)xs).
Proof. induction xs;[reflexivity|cbn [C.list_wire listing map];change(cell(image ci t a)(image ci t(C.list_wire xs))=cell(image ci t a)(listing(map(image ci t)xs)));now rewrite IHxs]. Qed.
Lemma cw {A B:Set}(t:A->term symbol B)bs:image ci t(C.word bs)=word bs.
Proof. unfold image;now rewrite cword,sub_word. Qed.
Lemma donor_image {A B:Set}(t:A->term symbol B)f p:image ci t(C.don f p)=donor f p.
Proof. unfold C.don,C.bus;rewrite image_node;cbn [map];now rewrite !cw. Qed.
Lemma window_image {A B:Set}(t:A->term symbol B)f p:image ci t(C.nom f p)=window f p.
Proof. unfold C.nom,C.bus;rewrite image_node;cbn [map];now rewrite !cw. Qed.
Lemma nested_image {X A B:Set}(t:A->term symbol B)(old:X->term C.symbol A)(new:X->term symbol B)xss:
 (forall x,image ci t(old x)=new x)->image ci t(C.lists old xss)=nested(map(map new)xss).
Proof. intro I;unfold C.lists,nested;rewrite cmap,!map_map;f_equal;apply map_ext;intro xs;rewrite cmap,map_map;f_equal;apply map_ext;intro x;apply I. Qed.
Definition cut_start {A:Set} k f vs i(o:term symbol A):=equation(rawterm f vs)(atlas_c C.H.Walk[word(RadixScatterNextSeams.mask k f);cut C.Open[word(digits f i);o]]).
Definition cut_stop {A:Set} k f vs i(o:term symbol A):=equation(cut C.Separated[word(RadixScatterNextSeams.mask k f);word(digits f(i+C.total_windows k vs));nested(raw_donors f vs);nested(raw_windows k f vs)])o.
Lemma raw_views {A:Set} k f vs i(o:term symbol A):k<=f->Forall(fun v=>extent v<2^f)vs->i+C.total_windows k vs<2^f->
 line(cut_start k f vs i o)(C.charge k f vs)(cut_stop k f vs i o).
Proof. intros K Fit N;pose proof(@RadixScatterNextLinearTrace.install _ _ unit A ci C.positive positive C.table table(fun _=>eq_refl)hit_c(fun _=>o)_ _ _ (@C.extract unit k f vs i(var tt)K Fit N))as T.
 change(line(equation(image ci(fun _:unit=>o)(rename C.Old(C.H.atlas f vs)))(atlas_c C.H.Walk[image ci(fun _:unit=>o)(C.word(RadixScatterNextSeams.mask k f));cut C.Open[image ci(fun _:unit=>o)(C.word(digits f i));o]]))
 (C.charge k f vs)(equation(cut C.Separated[image ci(fun _:unit=>o)(C.word(RadixScatterNextSeams.mask k f));image ci(fun _:unit=>o)(C.word(digits f(i+C.total_windows k vs)));
 image ci(fun _:unit=>o)(C.lists(C.don f)(map C.donors vs));image ci(fun _:unit=>o)(C.lists(C.nom f)(map(C.windows k)vs))])o))in T.
 rewrite !cw,(@nested_image _ unit A (fun _=>o) (C.don f)(donor f)_ (donor_image _ f)),(@nested_image _ unit A (fun _=>o) (C.nom f)(window f)_ (window_image _ f)),!map_map in T.
 assert(H:image ci(fun _:unit=>o)(rename C.Old(C.H.atlas f vs))=rawterm f vs).
 { unfold image,C.H.atlas;rewrite !rename_twice;apply pure_atlas. }
 rewrite H in T;exact T. Qed.
Definition orig {A:Set} f p:=tagged f 0(enc E.Original[@word A(digits f p);word(digits f 0)]).
Lemma start_points {A:Set} f n vals(o:term symbol A):n<2^f->
 line(equation(word(digits f n))(enc(E.Down false true)[enc E.Go[listing vals;o]]))((2*f+2)*S n)
 (equation(enc E.Done[listing(map(orig f)(seq 0(S n))++vals)])o).
Proof. intro B;set(g:=fun b:bool=>if b then listing vals else o).
 pose proof(@RadixScatterNextLinearTrace.install _ _ bool A Old E.positive positive E.table table(fun _=>eq_refl)hit_e g _ _ _ (@E.originals bool f n(var true)(var false)B))as T.
 assert(X:forall xs,image Old g(E.consall f xs(var true))=listing(map(orig f)xs++vals)).
 { induction xs as[|p xs IH];[reflexivity|]. change(cell(image Old g(E.row f p))(image Old g(E.consall f xs(var true)))=cell(orig f p)(listing(map(orig f)xs++vals))).
   rewrite IH;f_equal;unfold E.row,E.orig,E.keyed,E.bus,orig,tagged,enc,flat;rewrite !image_node;cbn[map];unfold image;cbn [rename sub_term map];rewrite !eword,!sub_word;unfold E.zeroes;rewrite <-RadixScatterNextAtlasHost.zero_digits;reflexivity. }
 change(line(equation(image Old g(E.word(digits f n)))(enc(E.Down false true)[enc E.Go[listing vals;o]]))((2*f+2)*S n)(equation(enc E.Done[image Old g(E.consall f(seq 0(S n))(var true))])o))in T.
 rewrite X in T;unfold image in T;now rewrite eword,sub_word in T. Qed.
Definition virtual {A:Set} f:=tagged f 0(@donor A f(Segment 0(2^f-1)0)).
Definition donor_list {A:Set} f vs:=@virtual A f::tagged_rows f 1(raw_donors f vs).
Definition parent_list {A:Set} k f c vs:=map(@orig A f)(seq 0(S c))++tagged_rows f 0(raw_windows k f vs).
Definition count k c vs:=S c+C.total_windows k vs.
Definition start {A:Set} j f c vs(o:term symbol A):=equation(word(digits f c))(enc(E.Seed true true)[bus Begin[rawterm f vs;word(RadixScatterNextSeams.mask(S j)f);o]]).
Definition ready {A:Set} j f c vs(o:term symbol A):=let h:=F.home_width(count(S j)c vs)in
 equation(bus Ready[listing(donor_list f vs);listing(parent_list(S j)f c vs);word(digits f c);word(RadixScatterNextSeams.mask(S j)f);
 word(digits f(2^j));word(repeat false h);word(repeat true h);word(repeat true h);word(repeat true f)])o.
Definition bill j f c vs:=C.charge(S j)f vs+F.charge f(@raw_donors unit f vs)+F.charge f(@raw_windows unit(S j)f vs)+(2*f+2)*S c+8*f+14.
Lemma donor_charges {A:Set} f vs:F.charge f(@raw_donors A f vs)=F.charge f(@raw_donors unit f vs).
Proof. unfold F.charge,raw_donors,F.slots;rewrite !length_map;f_equal;f_equal;f_equal;f_equal;rewrite !map_map;apply map_ext;intro v;now rewrite !length_map. Qed.
Lemma window_charges {A:Set} k f vs:F.charge f(@raw_windows A k f vs)=F.charge f(@raw_windows unit k f vs).
Proof. unfold F.charge,raw_windows,F.slots;rewrite !length_map;f_equal;f_equal;f_equal;f_equal;rewrite !map_map;apply map_ext;intro v;now rewrite !length_map. Qed.
Theorem generate {A:Set} j f c vs(o:term symbol A):j<f->Forall(fun v=>extent v<2^f)vs->S(length vs)<=2^f->count(S j)c vs<2^f->
 line(start j f c vs o)(bill j f c vs)(ready j f c vs o).
Proof. intros J Fit V N;set(k:=S j);set(u:=@raw_donors A f vs);set(ps:=@raw_windows A k f vs).
 set(D:=F.charge f u);set(P:=F.charge f ps);set(W:=C.charge k f vs).
 assert(Ul:length u=length vs)by(unfold u,raw_donors;apply length_map).
 assert(Pl:length ps=length vs)by(unfold ps,raw_windows;apply length_map).
 assert(Cap:c<2^f)by(unfold count in N;lia).
 assert(B:bill j f c vs=(2*f+1)+S(W+S(D+S(S f+S(P+S(S f+S(((2*f+2)*S c)+S((2*f+1)+S((2*f+1)+1))))))))).
 { unfold bill,W,D,P,u,ps;rewrite (@donor_charges A f vs),(@window_charges A k f vs);unfold k;lia. }
 rewrite B;eapply RadixScatterNextLinearTrace.join;[apply (@seeds A f c (bus Begin[rawterm f vs;word(RadixScatterNextSeams.mask k f);o]) Cap)|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply(@raw_views A k f vs(S c));[unfold k;lia|exact Fit|exact N]|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply(@flatten A f u 1);lia|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply clear_count|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply(@flatten A f ps 0);lia|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply clear_count|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply(@start_points A f c(tagged_rows f 0 ps));assumption|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply(@width A f(count k c vs));assumption|].
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply(@stride A j f);assumption|].
 apply RadixScatterNextLinearTrace.once;reflexivity.
Qed.
Lemma candidates_bounded k v:length(C.windows k v)<=length v.
Proof. unfold C.windows;rewrite <-(@C.M.prefix_length v 0);induction(prefix 0 v)as[|p rs IH];[reflexivity|].
 cbn[C.nominations length];destruct(C.M.chosen k p rs);cbn;lia. Qed.
Theorem work_bound j f c vs:bill j f c vs<=(21*f+43)*piece_count vs+(7*f+21)*length vs+(2*f+2)*S c+8*f+20.
Proof. assert(D:F.slots(@raw_donors unit f vs)<=piece_count vs).
 { unfold F.slots,raw_donors,piece_count;induction vs as[|v vs IH];[reflexivity|]. cbn [map fold_right];rewrite length_map;apply Nat.add_le_mono;[apply cells_per_view|exact IH]. }
 assert(P:F.slots(@raw_windows unit(S j)f vs)<=piece_count vs).
 { clear D;unfold F.slots,raw_windows,piece_count;induction vs as[|v vs IH];[reflexivity|]. cbn [map fold_right];rewrite length_map;apply Nat.add_le_mono;[apply candidates_bounded|exact IH]. }
 pose proof(C.work_bound f(S j)vs)as B;unfold bill,F.charge;change(length(@raw_donors unit f vs))with(length(map(fun v=>map(@donor unit f)(C.donors v))vs)).
 change(length(@raw_windows unit(S j)f vs))with(length(map(fun v=>map(@window unit f)(C.windows(S j)v))vs));rewrite !length_map;nia. Qed.
Print Assumptions signature.
Print Assumptions generate.
Print Assumptions work_bound.
