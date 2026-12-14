From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector RAMPortGraph RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixScatterNextAtlasStream RadixBackendWire SparseViewNames.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive cmd:Set:=Resize|EmptyWord|FullWord(b:bool)|Back(b:bool)|Skip|Pair|WalkView|Piece|Source|Length|PutPiece|WalkAtlas|More|PutView.
Inductive label:Set:=K(s:RadixPorts.symbol)|Out(s:RadixPorts.symbol)|C(s:cmd).
Definition pos k:=match k with K s|Out s=>RadixPorts.positive s|C Pair=>true|_=>false end.
Definition aux k:=match k with K s|Out s=>RadixPorts.aux s|C Resize|C(FullWord _)|C Pair|C WalkView|C WalkAtlas|C More|C PutView=>2|C Piece|C Source|C Length|C PutPiece=>3|_=>1 end.
Definition c {A:Set} s(xs:list(term label A)):=node(C s)xs.
Definition k {A:Set} s(xs:list(term label A)):=node(K s)xs.
Definition render {A:Set} s(xs:list(term label A)):=node(Out s)xs.
Definition stop {A:Set}:term label A:=render RadixPorts.EndKey[].
Definition outbit {A:Set} b(x:term label A):=render(RadixPorts.Digit b)[x].
Definition v:=@var label nat.
Definition empty {A:Set}:term label A:=k RadixPorts.EndKey[].
Definition bit {A:Set} b(x:term label A):=k(RadixPorts.Digit b)[x].
Definition branch {A:Set}(x y:term label A):=render RadixPorts.Branch[x;y].
Definition piece {A:Set}(x y:term label A):=render RadixPorts.Single[x;y].
Definition answer {A:Set} gauge x(o:term label A):=equation(c Pair[gauge;x])o.
Definition table(p n:label):option(graph label nat):=match p,n with
 |K RadixPorts.EndKey,C Resize=>Some(equation(v 0)(c EmptyWord[v 1]))
 |K(RadixPorts.Digit b),C Resize=>Some(equation(v 1)(c(FullWord b)[v 0;v 2]))
 |K RadixPorts.EndKey,C EmptyWord=>Some(answer empty stop(v 0))
 |K(RadixPorts.Digit false),C EmptyWord=>Some(equation empty(c Resize[v 0;c(Back false)[v 1]]))
 |K RadixPorts.EndKey,C(FullWord _)=>Some(equation(v 0)(c Skip[v 1]))
 |K(RadixPorts.Digit false),C(FullWord b)=>Some(equation(v 1)(c Resize[v 0;c(Back b)[v 2]]))
 |K RadixPorts.EndKey,C Skip=>Some(answer empty stop(v 0))
 |K(RadixPorts.Digit _),C Skip=>Some(equation(v 0)(c Skip[v 1]))
 |C Pair,C(Back b)=>Some(answer(bit false(v 0))(outbit b(v 1))(v 2))
 |K RadixPorts.EndKey,C WalkView|K RadixPorts.EndKey,C WalkAtlas=>Some(answer(v 0)stop(v 1))
 |K RadixPorts.Branch,C WalkView=>Some(equation(v 0)(c Piece[v 1;v 2;v 3]))
 |K RadixPorts.Single,C Piece=>Some(equation(v 0)(c Resize[v 3;c Source[v 1;v 2;v 4]]))
 |C Pair,C Source=>Some(equation(v 2)(c Resize[v 0;c Length[v 1;v 3;v 4]]))
 |C Pair,C Length=>Some(equation(v 3)(c WalkView[v 0;c PutPiece[v 2;v 1;v 4]]))
 |C Pair,C PutPiece=>Some(answer(v 0)(branch(piece(v 2)(v 3))(v 1))(v 4))
 |K RadixPorts.Branch,C WalkAtlas=>Some(equation(v 0)(c WalkView[v 2;c More[v 1;v 3]]))
 |C Pair,C More=>Some(equation(v 2)(c WalkAtlas[v 0;c PutView[v 1;v 3]]))
 |C Pair,C PutView=>Some(answer(v 0)(branch(v 2)(v 1))(v 3))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some h=>
 pos p &&negb(pos n)&&conserved(free_names h)(seq 0(aux p+aux n))&&bound_ok h&&graph_arity aux h&&(size h<=?8)end.
Lemma checked_all p n:checked p n=true.
Proof. destruct p as[p|p|p],n as[n|n|n];try reflexivity;destruct p,n;try reflexivity;repeat match goal with t:bool|-_=>destruct t end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 8.
Proof. intros p n g E;pose proof(checked_all p n)as H;unfold checked in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Definition word {A:Set} bs:=rename K(@RadixPorts.bits A bs).
Definition rendered {A:Set} bs:=rename Out(@RadixPorts.bits A bs).
Definition gauge {A:Set} n:term label A:=word(repeat false n).
Fixpoint resized n(bs:list bool):list bool:=match n with 0=>[]|S n=>hd false bs::resized n(tl bs)end.
Lemma resized_digits n:forall bs,resized n bs=digits n(number bs).
Proof. induction n;intros[|b bs];try reflexivity.
 - cbn[resized hd tl number digits];rewrite IHn;reflexivity.
 - cbn[resized hd tl number digits];rewrite IHn;destruct b;cbn[Nat.b2n];rewrite ?Nat.add_0_l;f_equal.
   + rewrite Nat.odd_add,Nat.odd_mul;reflexivity.
   + change(digits n(number bs)=digits n(Nat.div2(S(2*number bs))));now rewrite Nat.div2_succ_double.
   + rewrite Nat.odd_mul;reflexivity.
   + now rewrite Nat.div2_double.
Qed.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Ltac step1:=eapply RadixBackendWire.link;[fire|].
Lemma discard {A:Set} bs(o:term label A):RadixBackendWire.path pos table(equation(word bs)(c Skip[o]))(S(length bs))(S(length bs))(answer empty stop o).
Proof. induction bs;[fire|]. destruct a; (eapply RadixBackendWire.step with(v:=1)(n:=S(length bs))(w:=S(length bs));[apply RadixBackendWire.firing;reflexivity|exact IHbs]). Qed.
Lemma resize {A:Set} n:forall bs(o:term label A),exists d,RadixBackendWire.path pos table(equation(word bs)(c Resize[gauge n;o]))d d(answer(gauge n)(rendered(resized n bs))o) /\ d<=3*n+length bs+3.
Proof. induction n;intros[|b bs]o.
 - exists(1+1);split;[step1;fire|cbn;lia].
 - destruct b; (eexists;split;[step1;step1;apply discard|cbn[length];lia]).
 - destruct(IHn [](c(Back false)[o]))as[d[P C0]];eexists;split;[step1;step1;eapply RadixBackendWire.link;[exact P|fire]|cbn[length]in *;lia].
 - destruct(IHn bs(c(Back b)[o]))as[d[P C0]];destruct b; (eexists;split;[step1;step1;eapply RadixBackendWire.link;[exact P|fire]|cbn[length]in *;lia]). Qed.
Lemma field {A:Set} f n value(o:term label A):value<2^f->exists d,
 RadixBackendWire.path pos table(equation(word(digits f value))(c Resize[gauge n;o]))d d(answer(gauge n)(rendered(digits n value))o) /\ d<=3*n+f+3.
Proof. intro Fit;destruct(@resize A n(digits f value)o)as[d[P C0]];rewrite resized_digits,digits_number in P by assumption;rewrite digits_length in C0;exists d;auto. Qed.
Definition view {A:Set} f xs:=rename K(@RadixScatterNextAtlasStream.view_wire A f xs).
Definition atlas {A:Set} f xs:=rename K(@RadixScatterNextAtlasStream.atlas_wire A f xs).
Definition rendered_view {A:Set} f xs:=rename Out(@RadixScatterNextAtlasStream.view_wire A f xs).
Definition rendered_atlas {A:Set} f xs:=rename Out(@RadixScatterNextAtlasStream.atlas_wire A f xs).
Definition fits f(z:nat*nat):=fst z<2^f /\snd z<2^f.
Lemma view_fields {A:Set} f n xs:Forall(fits f)xs->forall(o:term label A),exists d,RadixBackendWire.path pos table
 (equation(view f xs)(c WalkView[gauge n;o]))d d(answer(gauge n)(rendered_view n xs)o) /\ d<=(6*n+2*f+11)*length xs+1.
Proof. induction 1 as[|[s len]xs [S0 L] All IH];intro o.
 - exists 1;split;[fire|cbn[length];lia].
 - set(k1:=c Source[word(digits f len);view f xs;o]);set(k2:=c Length[rendered(digits n s);view f xs;o]);set(k3:=c PutPiece[rendered(digits n s);rendered(digits n len);o]).
   destruct(@field A f n s k1 S0)as[d[P C0]];destruct(@field A f n len k2 L)as[e[Q C1]];destruct(IH k3)as[v[T C2]].
   eexists;split;[step1;step1;eapply RadixBackendWire.link;[exact P|];step1;eapply RadixBackendWire.link;[exact Q|];step1;eapply RadixBackendWire.link;[exact T|fire]|cbn[length];nia]. Qed.
Theorem atlas_fields {A:Set} f n xs:Forall(Forall(fits f))xs->forall(o:term label A),exists d,RadixBackendWire.path pos table
 (equation(atlas f xs)(c WalkAtlas[gauge n;o]))d d(answer(gauge n)(rendered_atlas n xs)o) /\ d<=(6*n+2*f+11)*SparseViewNames.piece_count xs+4*length xs+1.
Proof. induction 1 as[|z xs Z All IH];intro o.
 - exists 1;split;[fire|cbn[SparseViewNames.piece_count map fold_right length];lia].
 - destruct(@view_fields A f n z Z(c More[atlas f xs;o]))as[d[P C0]];destruct(IH(c PutView[rendered_view n z;o]))as[e[Q C1]];
   eexists;split;[step1;eapply RadixBackendWire.link;[exact P|];step1;eapply RadixBackendWire.link;[exact Q|fire]|].
   change(SparseViewNames.piece_count(z::xs))with(length z+SparseViewNames.piece_count xs);cbn[length];nia. Qed.
Print Assumptions atlas_fields.
