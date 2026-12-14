From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts.
From PTSrk.ExplicitPTS.research Require RadixScatterNextAtlasCut RadixScatterNextLinearTrace.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module C:=RadixScatterNextAtlasCut.
Inductive cmd:Set:=Walk|Scan|Retain|Next|More|Tagged|Done|Width|Put(b:bool)|Sized(live:bool).
Inductive symbol:Set:=Old(a:C.symbol)|Cmd(c:cmd).
Definition sort s:=Old(C.sort s).
Definition positive s:=match s with Old a=>C.positive a|Cmd Tagged|Cmd Done|Cmd(Sized _)=>true|_=>false end.
Definition arity s:=match s with Old a=>C.arity a|Cmd Walk|Cmd Next|Cmd More|Cmd Done|Cmd Tagged=>2|Cmd Scan|Cmd(Sized _)=>3|Cmd Retain=>4|_=>1 end.
Definition v:=@var symbol nat.
Definition bus {A:Set} c(ws:list(term symbol A)):=node(Cmd c)ws.
Definition common {A:Set} c(ws:list(term symbol A)):=node(Old(C.Cmd c))ws.
Definition z {A:Set}:term symbol A:=node(sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(t:term symbol A):=node(sort(RadixPorts.Digit b))[t].
Definition cell {A:Set}(head tail:term symbol A):=node(sort RadixPorts.Branch)[head;tail].
Definition extra(x:symbol)(y:cmd):option(graph symbol nat):=match x,y with
 |Old(C.Old(C.H.Old(C.H.P.Sort RadixPorts.Branch))),Walk=>Some(equation(v 0)(bus Scan[v 2;v 1;v 3]))
 |Old(C.Old(C.H.Old(C.H.P.Sort RadixPorts.EndKey))),Walk=>Some(equation(bus Done[v 0;z])(v 1))
 |Old(C.Old(C.H.Old(C.H.P.Sort RadixPorts.Branch))),Scan=>Some(equation(v 2)(common C.Copy[bus Retain[v 0;v 1;v 3;v 4]]))
 |Old(C.Old(C.H.Old(C.H.P.Sort RadixPorts.EndKey))),Scan=>Some(equation(v 0)(common(C.Inc true)[bus Next[v 1;v 2]]))
 |Old(C.Cmd C.Cloned),Retain=>Some(equation(v 3)(bus Scan[v 0;v 4;bus More[bus Tagged[v 1;v 2];v 5]]))
 |Old(C.Cmd C.Bumped),Next=>Some(equation(v 1)(bus Walk[v 0;v 2]))
 |Cmd Done,More=>Some(equation(bus Done[v 0;cell(v 2)(v 1)])(v 3))
 |Old(C.Old(C.H.Old(C.H.P.Sort(RadixPorts.Digit b)))),Width=>Some(equation(v 0)(bus Width[bus(Put b)[v 1]]))
 |Old(C.Old(C.H.Old(C.H.P.Sort RadixPorts.EndKey))),Width=>Some(equation(bus(Sized false)[z;z;z])(v 0))
 |Cmd(Sized h),Put b=>if h || b then Some(equation(bus(Sized true)[bit false(v 0);bit true(v 1);bit true(v 2)])(v 3))
   else Some(equation(bus(Sized false)[v 0;v 1;v 2])(v 3))
 |_,_=>None end.
Definition table x y:=match y with Cmd c=>extra x c|Old b=>match x with Old a=>option_map(place Old)(C.table a b)|_=>None end end.
Definition checked p c:=match extra p c with None=>true|Some g=>positive p && negb(positive(Cmd c)) && conserved(free_names g)(seq 0(arity p+arity(Cmd c))) && bound_ok g && graph_arity arity g && (size g<=?10)end.
Lemma extra_rules p c:checked p c=true.
Proof. destruct p as[[[[s|j]|j|j]|j]|j],c;try destruct s;try destruct j;try reflexivity;
 repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 10.
Proof. intros x y g E;destruct y as[b|c];[destruct x as[a|a];try discriminate|].
 - assert(Hit:intact positive arity(Old a)(Old b)g)by(eapply(@inherit _ _ Old C.positive positive C.arity arity C.table 10 a b g (fun _=>eq_refl)(fun _=>eq_refl)C.signature);exact E).
   change(option_map(place Old)(C.table a b)=Some g)in E;destruct(C.table a b)as[r|]eqn:R;try discriminate;inversion E;subst;unfold intact in Hit;rewrite regraph_size;destruct(@C.signature _ _ _ R)as(_&_&_&_&_&Size);intuition lia.
 - pose proof(extra_rules x c)as H;unfold checked in H;change(extra x c=Some g)in E;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
   destruct H as [[[[[Pol N] Fd] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition word {A:Set} bs:=rename sort(@RadixPorts.bits A bs).
Local Abbreviation line:=(RadixScatterNextLinearTrace.line positive table).
Lemma sub_word {A B:Set}(t:A->term symbol B)bs:sub_term t(word bs)=word bs.
Proof. induction bs;[reflexivity|change(bit a(sub_term t(word bs))=bit a(word bs));now rewrite IHbs]. Qed.
Lemma base_word {A:Set} bs:rename Old(@C.word A bs)=word bs.
Proof. unfold C.word;rewrite rename_twice;reflexivity. Qed.
Lemma copy {A:Set} f i(o:term symbol A):line(equation(word(digits f i))(common C.Copy[o]))(2*f+1)(equation(common C.Cloned[word(digits f i);word(digits f i)])o).
Proof. pose proof(@RadixScatterNextLinearTrace.install _ _ unit A Old C.positive positive C.table table (fun _=>eq_refl)
 (fun p n g E=>f_equal(option_map(place Old))E)(fun _=>o)_ _ _ (@C.copy_word unit f i(var tt)))as H.
 cbn [graft place sub_graph C.bus rename sub_term map]in H;now rewrite !base_word,!sub_word in H. Qed.
Lemma incr {A:Set} f i(o:term symbol A):i<2^f->line(equation(word(digits f i))(common(C.Inc true)[o]))(2*f+1)(equation(common C.Bumped[word(digits f(S i))])o).
Proof. intro Fit;pose proof(@RadixScatterNextLinearTrace.install _ _ unit A Old C.positive positive C.table table (fun _=>eq_refl)
 (fun p n g E=>f_equal(option_map(place Old))E)(fun _=>o)_ _ _ (@C.incr_word unit f i true(var tt)Fit))as H.
 cbn [graft place sub_graph C.bus rename sub_term map]in H;rewrite !base_word,!sub_word in H;change(Nat.b2n true)with 1 in H;now rewrite (Nat.add_1_r i)in H. Qed.
Fixpoint listing {A:Set}(xs:list(term symbol A)):=match xs with []=>z|x::ys=>cell x(listing ys)end.
Definition nested {A:Set} (xs:list(list(term symbol A))):=listing(map listing xs).
Definition keyed {A:Set} f i (x:term symbol A):=bus Tagged[word(digits f i);x].
Fixpoint flattened {A:Set} f i (xss:list(list(term symbol A))):list(term symbol A):=match xss with []=>[]|xs::tl=>
 map(keyed f i)xs++flattened f(S i)tl end.
Definition slots {X:Type}(xss:list(list X)):=fold_right Nat.add 0(map (@length X)xss).
Definition start {A:Set} f i xss(o:term symbol A):=equation(nested xss)(bus Walk[word(digits f i);o]).
Definition output {A:Set} f i xss(o:term symbol A):=equation(bus Done[word(digits f(i+length xss));listing(flattened f i xss)])o.
Definition charge {X:Type} f (xss:list(list X)):=(2*f+4)*length xss+(2*f+4)*slots xss+1.
Lemma inner {A:Set} f i xs:forall (rest o:term symbol A) ds dst final,
 (forall out:term symbol A,line(equation rest(bus Walk[word(digits f(S i));out]))ds(equation(bus Done[final;listing dst])out))->
 i<2^f->
 line(equation(listing xs)(bus Scan[word(digits f i);rest;o]))((2*f+4)*length xs+(2*f+3)+ds)
 (equation(bus Done[final;listing(map(keyed f i)xs++dst)])o).
Proof. induction xs as[|x xs IH];intros rest o ds dst final All Fit.
 - cbn [length];rewrite Nat.mul_0_r,Nat.add_0_l;replace(2*f+3+ds)with(S((2*f+1)+S ds))by lia.
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply incr;assumption|];eapply RadixScatterNextLinearTrace.fire;[reflexivity|apply All].
 - set(save:=bus More[keyed f i x;o]);specialize(IH rest save ds dst final All Fit).
   cbn[length];replace((2*f+4)*S(length xs)+(2*f+3)+ds)with(S((2*f+1)+S(((2*f+4)*length xs+(2*f+3)+ds)+1)))by lia.
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply copy|].
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[exact IH|apply RadixScatterNextLinearTrace.once;reflexivity].
Qed.
Theorem flatten {A:Set} f(xss:list(list(term symbol A))):forall i(o:term symbol A),i+length xss<=2^f->
 line(start f i xss o)(charge f xss)(output f i xss o).
Proof. induction xss as[|xs tl IH];intros i o Fit.
 - unfold start,output,charge,slots;cbn [length map fold_right];rewrite Nat.mul_0_r,!Nat.add_0_r;apply RadixScatterNextLinearTrace.once;reflexivity.
 - assert(C:S i+length tl<=2^f)by(cbn[length]in Fit;lia).
   replace(charge f(xs::tl))with(S((2*f+4)*length xs+(2*f+3)+charge f tl))by(unfold charge,slots;cbn [map length fold_right];nia).
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|];unfold output;cbn [flattened length];replace(i+S(length tl))with(S i+length tl)by lia.
   apply inner;[intros;apply(IH(S i)out C)|lia].
Qed.
Definition home_width n:=Nat.log2_up(S n).
Lemma width_bit b n:0<n->home_width(Nat.b2n b+2*n)=S(home_width n).
Proof. intro N;unfold home_width;rewrite !Nat.log2_up_eqn by (destruct b;cbn[Nat.b2n];lia);cbn [Nat.pred];f_equal.
 destruct b;[replace(Nat.b2n true+2*n)with(2*n+1)by(cbn[Nat.b2n];lia);apply Nat.log2_succ_double|apply Nat.log2_double];assumption. Qed.
Definition sized {A:Set} n(o:term symbol A):=let h:=home_width n in equation(bus(Sized(0<?n))[word(repeat false h);word(repeat true h);word(repeat true h)])o.
Theorem width {A:Set} bs:forall(o:term symbol A),line(equation(word bs)(bus Width[o]))(2*length bs+1)(sized(number bs)o).
Proof. induction bs as[|b bs IH];intro o;[apply RadixScatterNextLinearTrace.once;reflexivity|].
 cbn [length];replace(2*S(length bs)+1)with(S((2*length bs+1)+1))by lia;eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply(IH(bus(Put b)[o]))|];apply RadixScatterNextLinearTrace.once;unfold sized;cbn [number].
 destruct(Nat.eq_dec (number bs)0)as[Z|NZ];[rewrite Z;destruct b;reflexivity|].
 rewrite (@width_bit b(number bs)ltac:(lia)),(proj2(Nat.ltb_lt 0(number bs))ltac:(lia)),(proj2(Nat.ltb_lt 0 (Nat.b2n b+2*number bs))ltac:(lia))by lia;reflexivity. Qed.
Corollary measured_width {A:Set} f n(o:term symbol A):n<2^f->
 line(equation(word(digits f n))(bus Width[o]))(2*f+1)(sized n o).
Proof. intro B;pose proof(@width A(digits f n)o)as T;now rewrite digits_length,digits_number in T by assumption. Qed.
Print Assumptions signature.
Print Assumptions flatten.
Print Assumptions measured_width.
