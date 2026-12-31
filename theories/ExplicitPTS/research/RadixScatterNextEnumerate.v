From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixScatterNextGeometry.
From PTSrk.ExplicitPTS.research Require RadixScatterNextFlatten RadixScatterNextSeams RadixScatterNextAtlasHost RadixScatterNextLinearTrace RadixOperandScalar.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module F:=RadixScatterNextFlatten.
Inductive cmd:Set:=Down(seen borrow:bool)|Put(b d:bool)|Value(live:bool)|Go|Original|Done
 |Seed(carry first:bool)|Again(copy plus one:bool)|Seeded
 |Stride|Remember(b:bool)|Level(hi:bool).
Inductive symbol:Set:=Old(a:F.symbol)|Cmd(c:cmd).
Definition sort s:=Old(F.sort s).
Definition positive s:=match s with Old a=>F.positive a|Cmd(Value _)|Cmd Original|Cmd Done|Cmd Seeded|Cmd(Level _)=>true|_=>false end.
Definition arity s:=match s with Old a=>F.arity a|Cmd(Value b)=>if b then 4 else 3|Cmd Go|Cmd Original=>2
 |Cmd Seeded=>9|Cmd(Level _)=>3|_=>1 end.
Definition v:=@var symbol nat.
Definition bus {A:Set} c(ws:list(term symbol A)):=node(Cmd c)ws.
Definition z {A:Set}:term symbol A:=node(sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(t:term symbol A):=node(sort(RadixPorts.Digit b))[t].
Definition cell {A:Set}(head tail:term symbol A):=node(sort RadixPorts.Branch)[head;tail].
Definition keyed {A:Set}(id row:term symbol A):=node(Old(F.Cmd F.Tagged))[id;row].
Definition orig {A:Set}(p block id:term symbol A):=keyed id(bus Original[p;block]).
Definition extra(x:symbol)(y:cmd):option(graph symbol nat):=match x,y with
 |Old(F.Old(F.C.Old(F.C.H.Old(F.C.H.P.Sort(RadixPorts.Digit b))))),Down seen bor=>
    Some(equation(v 0)(bus(Down(seen||b)(bor && negb b))[bus(Put b(xorb b bor))[v 1]]))
 |Old(F.Old(F.C.Old(F.C.H.Old(F.C.H.P.Sort RadixPorts.EndKey)))),Down seen _=>
    Some(equation(bus(Value seen)(if seen then [z;z;z;z]else[z;z;z]))(v 0))
 |Cmd(Value true),Put b d=>Some(equation(bus(Value true)[bit b(v 0);bit d(v 1);bit false(v 2);bit false(v 3)])(v 4))
 |Cmd(Value false),Put b _=>Some(equation(bus(Value false)[bit b(v 0);bit false(v 1);bit false(v 2)])(v 3))
 |Cmd(Value true),Go=>Some(equation(v 1)(bus(Down false true)[bus Go[cell(orig(v 0)(v 2)(v 3))(v 4);v 5]]))
 |Cmd(Value false),Go=>Some(equation(bus Done[cell(orig(v 0)(v 1)(v 2))(v 3)])(v 4))
 |Old(F.Old(F.C.Old(F.C.H.Old(F.C.H.P.Sort(RadixPorts.Digit b))))),Seed c first=>
    Some(equation(v 0)(bus(Seed(c && b)false)[bus(Again b(xorb b c)first)[v 1]]))
 |Old(F.Old(F.C.Old(F.C.H.Old(F.C.H.P.Sort RadixPorts.EndKey)))),Seed _ _=>Some(equation(bus Seeded(repeat z 9))(v 0))
 |Cmd Seeded,Again b plus one=>Some(equation(bus Seeded[bit b(v 0);bit b(v 1);bit plus(v 2);bit false(v 3);bit one(v 4);bit false(v 5);bit false(v 6);bit true(v 7);bit false(v 8)])(v 9))
 |Old(F.Old(F.C.Old(F.C.H.Old(F.C.H.P.Sort(RadixPorts.Digit b))))),Stride=>Some(equation(v 0)(bus Stride[bus(Remember b)[v 1]]))
 |Old(F.Old(F.C.Old(F.C.H.Old(F.C.H.P.Sort RadixPorts.EndKey)))),Stride=>Some(equation(bus(Level false)[z;z;z])(v 0))
 |Cmd(Level hi),Remember b=>Some(equation(bus(Level b)[bit b(v 0);bit(b && negb hi)(v 1);bit true(v 2)])(v 3))
 |_,_=>None end.
Definition table x y:=match y with Cmd c=>extra x c|Old b=>match x with Old a=>option_map(place Old)(F.table a b)|_=>None end end.
Definition checked p c:=match extra p c with None=>true|Some g=>positive p && negb(positive(Cmd c)) && conserved(free_names g)(seq 0(arity p+arity(Cmd c))) && bound_ok g && graph_arity arity g && (size g<=?10)end.
Lemma extra_rules p c:checked p c=true.
Proof. destruct p as[[[[[s|j]|j|j]|j]|j]|j],c;try destruct s;try destruct j;try reflexivity;
 repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 10.
Proof. intros x y g E;destruct y as[b|c];[destruct x as[a|a];try discriminate|].
 - assert(Hit:intact positive arity(Old a)(Old b)g)by(eapply(@inherit _ _ Old F.positive positive F.arity arity F.table 10 a b g (fun _=>eq_refl)(fun _=>eq_refl)F.signature);exact E).
   change(option_map(place Old)(F.table a b)=Some g)in E;destruct(F.table a b)as[r|]eqn:R;try discriminate;inversion E;subst;unfold intact in Hit;rewrite regraph_size;destruct(@F.signature _ _ _ R)as(_&_&_&_&_&Size);intuition lia.
 - pose proof(extra_rules x c)as H;unfold checked in H;change(extra x c=Some g)in E;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
   destruct H as [[[[[Pol N] Fd] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition word {A:Set} bs:=rename sort(@RadixPorts.bits A bs).
Local Abbreviation line:=(RadixScatterNextLinearTrace.line positive table).
Fixpoint pred_word c bs:=match bs with []=>[]|b::tl=>xorb b c::pred_word(c && negb b)tl end.
Lemma pred_bits bs:forall c,c=true->0<number bs->pred_word c bs=digits(length bs)(number bs-1).
Proof. induction bs as[|b bs IH];intros _ -> V;[inversion V|].
 assert(N:forall xs,pred_word false xs=xs)by(induction xs as[|x xs I];[reflexivity|cbn[pred_word andb];rewrite I;destruct x;reflexivity]).
 assert(D:forall xs,digits(length xs)(number xs)=xs)by(intro xs;apply binary_injective;[apply digits_length|apply digits_number,word_range]).
 destruct b;cbn [length number pred_word andb negb xorb Nat.b2n].
 - rewrite N;replace(1+2*number bs-1)with(RadixOperandScalar.bitnum false(number bs))by(unfold RadixOperandScalar.bitnum;cbn;lia);rewrite RadixOperandScalar.digits_bit,D;reflexivity.
 - assert(P:0<number bs)by(cbn[number Nat.b2n]in V;lia);rewrite (IH true eq_refl P);replace(0+2*number bs-1)with(RadixOperandScalar.bitnum true(number bs-1))by(unfold RadixOperandScalar.bitnum;cbn;lia);rewrite RadixOperandScalar.digits_bit;reflexivity. Qed.
Definition zeroes f:=repeat false f.
Definition result {A:Set} seen bor bs(o:term symbol A):=let nonzero:=seen||existsb(fun x:bool=>x)bs in
 let zz:=word(zeroes(length bs))in equation(bus(Value nonzero)(if nonzero then [word bs;word(pred_word bor bs);zz;zz]else[word bs;zz;zz]))o.
Lemma decrement {A:Set} bs:forall seen bor(o:term symbol A),
 line(equation(word bs)(bus(Down seen bor)[o]))(2*length bs+1)(result seen bor bs o).
Proof. induction bs as[|b bs IH];intros;[unfold result;rewrite orb_false_r;destruct seen;apply RadixScatterNextLinearTrace.once;reflexivity|].
 cbn [length];replace(2*S(length bs)+1)with(S((2*length bs+1)+1))by lia;eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
 eapply RadixScatterNextLinearTrace.join;[apply(IH(seen||b)(bor && negb b)(bus(Put b(xorb b bor))[o]))|apply RadixScatterNextLinearTrace.once].
 unfold result;cbn[existsb];rewrite orb_assoc;destruct((seen||b)||existsb(fun x:bool=>x)bs);reflexivity. Qed.
Definition row {A:Set} f p:=orig(@word A(digits f p))(word(zeroes f))(word(zeroes f)).
Fixpoint consall {A:Set} f xs(t:term symbol A):=match xs with []=>t|p::tl=>cell(row f p)(consall f tl t)end.
Lemma consall_app {A:Set} f xs ys(t:term symbol A):consall f(xs++ys)t=consall f xs(consall f ys t).
Proof. induction xs;cbn;congruence. Qed.
Theorem originals {A:Set} f n:forall(acc o:term symbol A),n<2^f->
 line(equation(word(digits f n))(bus(Down false true)[bus Go[acc;o]]))((2*f+2)*S n)
 (equation(bus Done[consall f(seq 0(S n))acc])o).
Proof. induction n as[|n IH];intros acc o B;match type of B with ?n < _ => pose proof(@decrement A(digits f n)false true(bus Go[acc;o]))as D end.
 - unfold result in D;rewrite !digits_length,F.C.H.P.nonzero_digit,digits_number in D by assumption;cbn [orb]in D.
   replace((2*f+2)*1)with((2*f+1)+1)by lia;eapply RadixScatterNextLinearTrace.join;[exact D|apply RadixScatterNextLinearTrace.once;reflexivity].
 - unfold result in D;rewrite !digits_length,F.C.H.P.nonzero_digit,digits_number in D by assumption;cbn [orb]in D.
   rewrite (proj2(Nat.ltb_lt 0(S n))ltac:(lia)),pred_bits in D by(rewrite ?digits_number;auto;lia).
   rewrite digits_length,digits_number in D by assumption;replace(S n-1)with n in D by lia.
   specialize(IH(cell(row f(S n))acc)o ltac:(lia));replace((2*f+2)*S(S n))with((2*f+1)+S((2*f+2)*S n))by lia.
   eapply RadixScatterNextLinearTrace.join;[exact D|];eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
   rewrite seq_S,consall_app;replace(0+S n)with(S n)by lia;exact IH.
Qed.
Definition one_word f b:=match f with 0=>[]|S n=>b::repeat false n end.
Lemma one_zero f:one_word f false=zeroes f.
Proof. destruct f;reflexivity. Qed.
Lemma one_bits f b:one_word f b=digits f(Nat.b2n b).
Proof. destruct f;[reflexivity|];replace(Nat.b2n b)with(RadixOperandScalar.bitnum b 0)by(unfold RadixOperandScalar.bitnum;lia);rewrite RadixOperandScalar.digits_bit,RadixScatterNextAtlasHost.zero_digits;reflexivity. Qed.
Definition seeded {A:Set} c first bs(o:term symbol A):=let f:=length bs in let zz:=word(zeroes f)in
 equation(bus Seeded[word bs;word bs;word(digits f(number bs+Nat.b2n c));zz;word(one_word f first);zz;zz;word(repeat true f);zz])o.
Lemma seed {A:Set} bs:forall car first(o:term symbol A),line(equation(word bs)(bus(Seed car first)[o]))(2*length bs+1)(seeded car first bs o).
Proof. induction bs as[|b bs IH];intros;[apply RadixScatterNextLinearTrace.once;reflexivity|]. cbn[length];replace(2*S(length bs)+1)with(S((2*length bs+1)+1))by lia.
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply(IH(car && b)false(bus(Again b(xorb b car)first)[o]))|].
 apply RadixScatterNextLinearTrace.once;unfold seeded;cbn[number length];rewrite inc_word,(andb_comm car b),one_zero;reflexivity. Qed.
Definition trimdigit b hi:=b && negb hi.
Fixpoint steps ms:=match ms with []=>[]|b::tl=>trimdigit b(hd false tl)::steps tl end.
Definition stride_out {A:Set} ms(o:term symbol A):=equation(bus(Level(hd false ms))[word ms;word(steps ms);word(repeat true(length ms))])o.
Theorem stride {A:Set} ms:forall(o:term symbol A),line(equation(word ms)(bus Stride[o]))(2*length ms+1)(stride_out ms o).
Proof. induction ms;intros;[apply RadixScatterNextLinearTrace.once;reflexivity|]. cbn[length];replace(2*S(length ms)+1)with(S((2*length ms+1)+1))by lia.
 eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply(IHms(bus(Remember a)[o]))|apply RadixScatterNextLinearTrace.once;reflexivity]. Qed.
Lemma false_steps n:steps(repeat false n)=repeat false n.
Proof. induction n;[reflexivity|change(false::steps(repeat false n)=false::repeat false n);now rewrite IHn]. Qed.
Lemma dyad k n:steps(repeat true(S k)++repeat false n)=repeat false k++true::repeat false n.
Proof. induction k;[cbn[repeat List.app steps];rewrite false_steps;destruct n;reflexivity|].
 change(false::steps(repeat true(S k)++repeat false n)=false::repeat false k++true::repeat false n);now rewrite IHk. Qed.
Lemma power_digit k n:digits(S k+n)(2^k)=repeat false k++true::repeat false n.
Proof. induction k;[change(true::digits n 0=true::repeat false n);now rewrite RadixScatterNextAtlasHost.zero_digits|].
 replace(2^S k)with(RadixOperandScalar.bitnum false(2^k))by(unfold RadixOperandScalar.bitnum;rewrite Nat.pow_succ_r';cbn;lia).
 change(digits(S(S k+n))(RadixOperandScalar.bitnum false(2^k))=false::repeat false k++true::repeat false n).
 now rewrite RadixOperandScalar.digits_bit,IHk. Qed.
Theorem level {A:Set} j f(o:term symbol A):j<f->
 line(equation(word(RadixScatterNextSeams.mask(S j)f))(bus Stride[o]))(2*f+1)
 (equation(bus(Level true)[word(RadixScatterNextSeams.mask(S j)f);word(digits f(2^j));word(repeat true f)])o).
Proof. intro Fit;pose proof(@stride A(RadixScatterNextSeams.mask(S j)f)o)as T;unfold stride_out in T.
 rewrite RadixScatterNextSeamPorts.mask_width in T by lia;unfold RadixScatterNextSeams.mask in *;rewrite dyad,<-power_digit in T;replace(S j+(f-S j))with f in T by lia;exact T. Qed.
Lemma ones_bits f:repeat true f=digits f(2^f-1).
Proof. apply binary_injective;[rewrite repeat_length,digits_length;reflexivity|]. assert(N:forall n,number(repeat true n)+1=2^n)by(induction n;[reflexivity|cbn [repeat number Nat.b2n];rewrite Nat.pow_succ_r';lia]).
 rewrite digits_number;[pose proof(N f);lia|pose proof(N f);lia]. Qed.
Theorem seeds {A:Set} f c(o:term symbol A):c<2^f->
 line(equation(word(digits f c))(bus(Seed true true)[o]))(2*f+1)
 (equation(bus Seeded[word(digits f c);word(digits f c);word(digits f(S c));word(digits f 0);word(digits f 1);
 word(digits f 0);word(digits f 0);word(digits f(2^f-1));word(digits f 0)])o).
Proof. intro C;pose proof(@seed A(digits f c)true true o)as T;unfold seeded in T;rewrite digits_length,digits_number in T by assumption;rewrite one_bits,ones_bits in T;unfold zeroes in T;rewrite <-RadixScatterNextAtlasHost.zero_digits in T;change(Nat.b2n true)with 1 in T;rewrite (Nat.add_1_r c)in T;exact T. Qed.
Print Assumptions signature.
Print Assumptions originals.
Print Assumptions level.
Print Assumptions seeds.
