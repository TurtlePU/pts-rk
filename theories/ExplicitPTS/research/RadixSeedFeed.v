From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixScatterNextPacking RadixScatterNextLinearTrace RadixPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module P:=RadixScatterNextPacking. Module U:=RadixScatterNextLinearTrace.
Inductive token:Set:=Nil|Cons|End|Bit(b:bool).
Inductive cmd:Set:=Begin|Scan|Resize|ReadBit(b:bool)|Pad|Discard|Back(b:bool)|Sized|Row|Push|ListReady|Plan|Cast(b:bool)|CastBack(b:bool)|Changed|Height|Start|Packed|Clean(full:bool)|Emit.
Inductive symbol:Set:=From(s:token)|Gauge(bit:bool)|Pack(s:P.symbol)|C(s:cmd)|Boot.
Definition positive s:=match s with From _|Gauge _|C Sized|C ListReady|C Changed=>true|Pack a=>P.positive a|_=>false end.
Definition arity s:=match s with From Cons=>2|From(Bit _)|Gauge true=>1|From _|Gauge false=>0|Pack a=>P.arity a|Boot=>3
 |C Begin|C Height|C Start|C Emit=>3|C Scan|C Resize|C(ReadBit _)|C Sized|C Row|C Push|C ListReady|C Plan|C Packed=>2|C(Clean true)=>4|C(Clean false)=>3|_=>1 end.
Definition c {X:Set}k(ts:list(term symbol X)):=node(C k)ts.
Definition z {X:Set}:term symbol X:=node(Pack(P.Sort RadixPorts.EndKey))[].
Definition bit {X:Set}b(t:term symbol X):=node(Pack(P.Sort(RadixPorts.Digit b)))[t].
Definition pair {X:Set}(x y:term symbol X):=node(Pack(P.Sort RadixPorts.Single))[x;y].
Definition cons_ {X:Set}(x y:term symbol X):=node(Pack(P.Sort RadixPorts.Branch))[x;y].
Definition ge {X:Set}:term symbol X:=node(Gauge false)[].
Definition gb {X:Set}(x:term symbol X):=node(Gauge true)[x].
Definition v:=@var symbol nat.
Definition src {X:Set}a(ts:list(term symbol X)):=node(From a)ts.
Definition pk {X:Set}a(ts:list(term symbol X)):=node(Pack(P.Cmd a))ts.
Definition make {X:Set}b(x o:term symbol X):=equation(c Changed[bit b x])o.
Inductive key:Set:=Tok(s:token)|G(b:bool)|Zero|One|Done(full:bool)|Wrote|Rows|Changed_.
Definition tag k:=match k with Tok s=>From s|G b=>Gauge b|Zero=>Pack(P.Sort RadixPorts.EndKey)|One=>Pack(P.Sort(RadixPorts.Digit true))
 |Done b=>Pack(P.Cmd(P.Done b))|Wrote=>C Sized|Rows=>C ListReady|Changed_=>C Changed end.
Definition decode s:=match s with From a=>Some(Tok a)|Gauge b=>Some(G b)|Pack(P.Sort RadixPorts.EndKey)=>Some Zero|Pack(P.Sort(RadixPorts.Digit true))=>Some One
 |Pack(P.Cmd(P.Done b))=>Some(Done b)|C Sized=>Some Wrote|C ListReady=>Some Rows|C Changed=>Some Changed_|_=>None end.
Definition extra k op:option(graph symbol nat):=match k,op with
 |Tok Nil,Begin=>Some(equation(src Nil[])(c Scan[v 1;c Plan[v 0;v 2]]))
 |Tok Cons,Begin=>Some(equation(src Cons[v 0;v 1])(c Scan[v 3;c Plan[v 2;v 4]]))
 |Tok Nil,Scan=>Some(equation(c ListReady[v 0;z])(v 1))
 |Tok Cons,Scan=>Some(equation(v 0)(c Resize[v 2;c Row[v 1;v 3]]))
 |Tok End,Resize=>Some(equation(v 0)(c Pad[v 1]))
 |Tok(Bit b),Resize=>Some(equation(v 1)(c(ReadBit b)[v 0;v 2]))
 |G false,Pad=>Some(equation(c Sized[ge;z])(v 0))
 |G true,Pad=>Some(equation(v 0)(c Pad[c(Back false)[v 1]]))
 |G true,ReadBit b=>Some(equation(v 1)(c Resize[v 0;c(Back b)[v 2]]))
 |G false,ReadBit _=>Some(equation(v 0)(c Discard[v 1]))
 |Tok(Bit _),Discard=>Some(equation(v 0)(c Discard[v 1]))
 |Tok End,Discard=>Some(equation(c Sized[ge;z])(v 0))
 |Wrote,Back b=>Some(equation(c Sized[gb(v 0);bit b(v 1)])(v 2))
 |Wrote,Row=>Some(equation(v 2)(c Scan[v 0;c Push[pair z(v 1);v 3]]))
 |Rows,Push=>Some(equation(c ListReady[v 0;cons_(v 2)(v 1)])(v 3))
 |Rows,Plan=>Some(equation(v 0)(c(Cast false)[c Height[v 1;v 2;v 3]]))
 |G false,Cast _|Zero,Cast _=>Some(equation(c Changed[z])(v 0))
 |G true,Cast b|One,Cast b=>Some(equation(v 0)(c(Cast b)[c(CastBack b)[v 1]]))
 |Changed_,CastBack b=>Some(make b(v 0)(v 1))
 |Changed_,Height=>Some(equation(v 2)(c(Cast true)[c Start[v 1;v 0;v 3]]))
 |Changed_,Start=>Some(equation(v 1)(pk(P.Take P.Packet)[v 0;c Packed[v 2;v 3]]))
 |Done true,Packed=>Some(equation(v 1)(c(Clean true)[v 0;v 2;v 3;v 4]))
 |Done false,Packed=>Some(equation(v 1)(c(Clean false)[v 0;v 2;v 3]))
 |Zero,Clean true=>Some(equation(v 0)(c(Cast false)[c Emit[v 1;v 2;v 3]]))
 |Zero,Clean false=>Some(equation(v 0)(c(Cast false)[c Emit[z;v 1;v 2]]))
 |Changed_,Emit=>Some(equation(v 1)(node Boot[v 2;v 0;v 3]))
 |_,_=>None end.
Definition table x y:=match y with Pack n=>match x with Pack p=>option_map(place Pack)(P.table p n)|_=>None end
 |C n=>match decode x with Some k=>extra k n|None=>None end|_=>None end.
Lemma decoded x k:decode x=Some k->x=tag k.
Proof. unfold decode;repeat match goal with |-context[match ?s with _=>_ end]=>destruct s end;try discriminate;intros E;inversion E;reflexivity. Qed.
Definition checked a s:=match extra a s with None=>true|Some g=>positive(tag a) && negb(positive(C s)) && conserved(free_names g)(seq 0(arity(tag a)+arity(C s))) && bound_ok g && graph_arity arity g && (size g<=?7)end.
Lemma extra_rules a s:checked a s=true. Proof. destruct a,s;repeat match goal with k:token|-_=>destruct k|b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 7.
Proof. intros x y g T0;destruct y as[a|b|n|op|];try discriminate.
 - destruct x as[x|x|p|x|];try discriminate;assert(F:intact positive arity(Pack p)(Pack n)g)by(eapply(@inherit _ _ Pack P.positive positive P.arity arity P.table 5 p n g(fun _=>eq_refl)(fun _=>eq_refl)P.signature);exact T0).
   change(option_map(place Pack)(P.table p n)=Some g)in T0;destruct(P.table p n)as[r|]eqn:E;try discriminate;inversion T0;subst;unfold intact in F;rewrite regraph_size;destruct(@P.signature _ _ _ E)as(_&_&_&_&_&Size);intuition lia.
 - change(match decode x with Some k=>extra k op|None=>None end=Some g)in T0;destruct(decode x)as[k|]eqn:E;try discriminate;apply decoded in E;subst;pose proof(extra_rules k op)as F;unfold checked in F;rewrite T0,!andb_true_iff,negb_true_iff,Nat.leb_le in F;destruct F as[[[[[Pol N] Fr] Bd] Ar] Size];repeat split;auto using conservation,internal_ok. Qed.
Fixpoint gauge {X:Set}(n:nat):term symbol X:=match n with 0=>ge|S k=>gb(gauge k)end.
Fixpoint raw {X:Set}bs:term symbol X:=match bs with []=>src End[]|b::tl=>src(Bit b)[raw tl]end.
Fixpoint words {X:Set}xs:term symbol X:=match xs with []=>src Nil[]|w::tl=>src Cons[raw w;words tl]end.
Definition std s:=Pack(P.Sort s).
Definition word {X:Set} bs:=rename std(@RadixPorts.bits X bs).
Fixpoint resized n bs:=match n with 0=>[]|S k=>hd false bs::resized k(tl bs)end.
Fixpoint listing {X:Set}xs:term symbol X:=match xs with []=>z|bs::tl=>cons_(pair z(word bs))(listing tl)end.
Local Abbreviation run:=(U.line positive table).
Lemma trunc {X:Set} bs(o:term symbol X):run(equation(raw bs)(c Discard[o]))(S(length bs))(equation(c Sized[ge;z])o).
Proof. induction bs;[apply U.once;reflexivity|eapply U.fire;[reflexivity|apply IHbs]]. Qed.
Lemma padding {X:Set}n:forall(o:term symbol X),run(equation(gauge n)(c Pad[o]))(2*n+1)(equation(c Sized[gauge n;word(repeat false n)])o).
Proof. induction n;intro;[apply U.once;reflexivity|];replace(2*S n+1)with(S((2*n+1)+1))by lia;eapply U.fire;[reflexivity|];eapply U.join;[apply IHn|apply U.once;reflexivity]. Qed.
Lemma resized_empty n:resized n []=repeat false n. Proof. induction n;[reflexivity|cbn[resized repeat tl hd];now rewrite IHn]. Qed.
Lemma resized_digits n:forall bs,resized n bs=digits n(number bs).
Proof. induction n;intros[|b bs];try reflexivity.
 - cbn[resized hd tl number digits];rewrite IHn;reflexivity.
 - cbn[resized hd tl number digits];rewrite IHn;destruct b;cbn[Nat.b2n];rewrite ?Nat.add_0_l;f_equal.
   + rewrite Nat.odd_add,Nat.odd_mul;reflexivity.
   + change(digits n(number bs)=digits n(Nat.div2(S(2*number bs))));now rewrite Nat.div2_succ_double.
   + rewrite Nat.odd_mul;reflexivity.
   + now rewrite Nat.div2_double.
Qed.
Lemma resize {X:Set} n:forall bs(o:term symbol X),exists d,run(equation(raw bs)(c Resize[gauge n;o]))d(equation(c Sized[gauge n;word(resized n bs)])o) /\ d<=3*n+length bs+3.
Proof. induction n;intros[|b bs]o.
 - exists 2;split;[do 2(eapply U.fire;[reflexivity|]);constructor|lia].
 - exists(S(S(S(length bs))));split;[do 2(eapply U.fire;[reflexivity|]);apply trunc|cbn [length];lia].
 - exists(S(2*S n+1));split;[rewrite resized_empty;eapply U.fire;[reflexivity|apply padding]|lia].
 - destruct(IHn bs(c(Back b)[o]))as[d[R E]];exists(S(S(d+1)));split;[do 2(eapply U.fire;[reflexivity|]);eapply U.join;[exact R|apply U.once;reflexivity]|cbn[length];lia]. Qed.
Definition rwcost n xs:=1+fold_right Nat.add 0(map(fun x:list bool=>3*n+length x+6)xs).
Theorem scan_words {X:Set} n xs:forall(o:term symbol X),exists d,run(equation(words xs)(c Scan[gauge n;o]))d(equation(c ListReady[gauge n;listing(map(resized n)xs)])o) /\d<=rwcost n xs.
Proof. induction xs;intro o.
 - exists 1;split;[apply U.once;reflexivity|reflexivity].
 - destruct(resize n a(c Row[words xs;o]))as[d[R D]];destruct(IHxs(c Push[pair z(word(resized n a));o]))as[e[T E]].
   exists(S(d+S(e+1)));split;[|unfold rwcost in *;cbn [map fold_right];lia].
   eapply U.fire;[reflexivity|];eapply U.join;[exact R|];eapply U.fire;[reflexivity|];eapply U.join;[exact T|apply U.once;reflexivity]. Qed.
Lemma cast_ {X:Set} n:forall b(o:term symbol X),run(equation(gauge n)(c(Cast b)[o]))(2*n+1)(equation(c Changed[word(repeat b n)])o).
Proof. induction n;intros;[apply U.once;reflexivity|];replace(2*S n+1)with(S((2*n+1)+1))by lia;eapply U.fire;[reflexivity|];eapply U.join;[apply IHn|apply U.once;reflexivity]. Qed.
Lemma recast {X:Set} n:forall(o:term symbol X),run(equation(word(repeat true n))(c(Cast false)[o]))(2*n+1)(equation(c Changed[word(repeat false n)])o).
Proof. induction n;intros;[apply U.once;reflexivity|];replace(2*S n+1)with(S((2*n+1)+1))by lia;eapply U.fire;[reflexivity|];eapply U.join;[apply IHn|apply U.once;reflexivity]. Qed.
Print Assumptions signature.
Print Assumptions scan_words.
