From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixBackendStream RadixPositionPorts RadixPositionScan RadixPositionTable RadixOrdinaryLift RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive ctl:Set:=First|Second(b:bool)|Compare(acc:bool)|Other(acc left:bool)|End(acc:bool)|Bit(b:bool)|Report(left right:bool)|Answer(eq left right:bool).
Inductive label:Set:=K(s:RadixPositionPorts.label)|C(c:ctl).
Definition pos s:=match s with K k=>RadixPositionPorts.pos k|C(Bit _)|C(Answer _ _ _)=>true|_=>false end.
Definition aux s:=match s with K k=>RadixPositionPorts.aux k|C First|C(Compare _)|C(Other _ _)=>2|C(Second _)=>4|C(Answer _ _ _)=>6|C(Report _ _)=>7|C(Bit _)=>0|_=>1 end.
Definition c {U:Set} k(xs:list(term label U)):=node(C k)xs.
Definition mem {U:Set} k(xs:list(term label U)):=node(K(RadixPositionPorts.Mem(RadixRAMTrie.New k)))xs.
Definition scan {U:Set} k(xs:list(term label U)):=node(K(RadixPositionPorts.C k))xs.
Definition v:=@var label nat.
Inductive event:Set:=Found(b:bool)|Digit(b:bool)|Nil|Done(b:bool).
Definition name z:=match z with Found b=>K(RadixPositionPorts.C(RadixPositionPorts.Found b))|Digit b=>K(RadixPositionPorts.Mem(RadixRAMTrie.hd(NetWords.Digit b)))|Nil=>K(RadixPositionPorts.Mem(RadixRAMTrie.hd NetWords.E))|Done b=>C(Bit b)end.
Definition detect p:=match p with K(RadixPositionPorts.C(RadixPositionPorts.Found b))=>Some(Found b)|C(Bit b)=>Some(Done b)
 |K(RadixPositionPorts.Mem(RadixRAMTrie.Old t))=>match RadixBackendStream.head_at t with Some(NetWords.Digit b)=>Some(Digit b)|Some NetWords.E=>Some Nil|_=>None end|_=>None end.
Definition rules z n:option(graph label nat):= match z,n with
 |Found b,First=>Some(equation(v 0)(mem RadixRAMTrie.Read[v 5;scan RadixPositionPorts.Resolve[v 1;c(Second b)[v 2;v 3;v 4;v 6]]]))
 |Found b,Second a=>Some(equation(v 6)(c(Compare true)[v 3;c(Report a b)[v 0;v 1;v 5;v 7;v 2;v 4;v 8]]))
 |Nil,Compare a=>Some(equation(v 0)(c(End a)[v 1]))|Digit x,Compare a=>Some(equation(v 1)(c(Other a x)[v 0;v 2]))
 |Nil,End a=>Some(equation(c(Bit a)[])(v 0))|Digit y,Other a x=>Some(equation(v 1)(c(Compare(a&&Bool.eqb x y))[v 0;v 2]))
 |Done b,Report l r=>Some(equation(c(Answer b l r)[v 0;v 1;v 2;v 3;v 4;v 5])(v 6))|_,_=>None end.
Definition table p n:=match n with K y=>match p with K x=>option_map(place K)(RadixPositionPorts.table x y)|_=>None end|C y=>match detect p with Some z=>rules z y|_=>None end end.
Lemma parent p n:table(K p)(K n)=option_map(place K)(RadixPositionPorts.table p n). Proof. reflexivity. Qed.
Lemma event_of x z:detect x=Some z->name z=x.
Proof. unfold detect;destruct x as[x|c];[destruct x as[x|x|x];try discriminate;[destruct x as[x|x];try discriminate;destruct(RadixBackendStream.head_at x)as[h|]eqn:Ex;try discriminate;destruct h|destruct x]|destruct c];try discriminate;intro E;injection E as <-;try reflexivity;apply RadixBackendStream.known_data in Ex;now subst. Qed.
Definition checked z s:=match rules z s with Some g=>pos(name z)&&negb(pos(C s))&&conserved(free_names g)(seq 0(aux(name z)+aux(C s)))&&bound_ok g&&graph_arity aux g&&(size g<=?12)|None=>true end.
Lemma rows z s:checked z s=true. Proof. destruct z,s;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros p n g E;destruct n as[n|n].
 - destruct p as[p|p];try discriminate;rewrite parent in E;destruct(RadixPositionPorts.table p n)as[z|]eqn:S;try discriminate;injection E as <-;exact(@embedded _ _ K _ _ _ _ _ _ _ _ _(fun _=>eq_refl)(fun _=>eq_refl)RadixPositionPorts.signature S).
 - change(match detect p with Some z=>rules z n|_=>None end=Some g)in E;destruct(detect p)as[z|]eqn:Z;try discriminate;rewrite <-(event_of _ Z);pose proof(rows z n)as B;unfold checked in B;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in B;destruct B as[[[[[L N] Q] I] A] M];repeat split;auto using conservation,internal_ok. Qed.
Definition word {U:Set} bs:=rename K(@RadixPositionScan.memword U bs).
Definition store {U:Set} t:=rename K(@RadixPositionScan.store U t).
Definition query {U:Set} k t m(o:term label U):=equation(store t)(mem RadixRAMTrie.Read[word k;scan RadixPositionPorts.Resolve[store m;o]]).
Definition found {U:Set} t m z(o:term label U):=equation(scan(RadixPositionPorts.Found(RadixPositionTable.closed0 z))[store t;store m;word(RadixPositionTable.start z);word(RadixPositionTable.name z);word(RadixPositionTable.finish z)])o.
Lemma memground {U V:Set} bs(f:U->term label V):sub_term f(@word U bs)=word bs.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ K(fun X=>@RadixPositionScan.memword X bs));intros;apply RadixPositionScan.ground_word. Qed.
Lemma dbground {U V:Set} t(f:U->term label V):sub_term f(@store U t)=store t.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ K(fun X=>@RadixPositionScan.store X t));intros;apply RadixPositionScan.ground_store. Qed.
Definition present t m k z:=RadixRAMTrie.fits(length k)t /\RadixRAMTrie.fits(length(RadixPositionTable.start z))m /\RadixRAMTrie.read k t=Some(RadixPositionTable.tag false,RadixPositionTable.start z,RadixPositionTable.start z) /\RadixRAMTrie.read(RadixPositionTable.start z)m=Some(RadixPositionTable.value z).
Lemma locate {U:Set} t m k z(o:term label U):present t m k z->exists d,RadixBackendWire.path pos table(query k t m o)d d(found t m z o) /\d<=3*length k+7*length(RadixPositionTable.start z)+2*(length(RadixPositionTable.name z)+length(RadixPositionTable.finish z))+20.
Proof. intros[T[M[A B]]];destruct(@RadixPositionScan.argument_read unit k t m z(var tt)T M A B)as[d[R Cost]];pose proof(@RadixBackendWire.transferred _ _ _ _ K(fun _:unit=>o)RadixPositionPorts.pos pos RadixPositionPorts.table table(fun _=>eq_refl)parent _ _ _ _ R)as H;
 unfold graft,RadixPositionScan.query,RadixPositionScan.found in H;cbn [place sub_graph RadixPositionPorts.m RadixPositionPorts.c rename sub_term map]in H;pose proof(@memground unit U)as G;pose proof(@dbground unit U)as D;unfold word in G;unfold store in D;rewrite !G,!D in H;exists d;auto. Qed.
Definition agree x y:=if list_eq_dec Bool.bool_dec x y then true else false.
Lemma equal_bits {U:Set} x:forall y acc(o:term label U),length x=length y->RadixBackendWire.path pos table(equation(word x)(c(Compare acc)[word y;o]))(2*length x+2)(2*length x+2)(equation(c(Bit(acc&&agree x y))[])o).
Proof. induction x as[|a x IH];intros[|b y]acc o Len;try discriminate.
 - destruct acc;(eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]).
 - assert(E:acc&&agree(a::x)(b::y)=(acc&&Bool.eqb a b)&&agree x y)by(unfold agree;destruct (list_eq_dec Bool.bool_dec (a::x)(b::y)),(list_eq_dec Bool.bool_dec x y),a,b,acc;try reflexivity;congruence).
 rewrite E;replace(2*length(a::x)+2)with(1+(1+(2*length x+2)))by(cbn[length];lia).
 eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|];eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|apply IH;now injection Len]. Qed.
Definition input {U:Set} u v0 t m(o:term label U):=query u t m(c First[word v0;o]).
Definition answer {U:Set} t m x y(o:term label U):=equation(c(Answer(agree(RadixPositionTable.name x)(RadixPositionTable.name y))(RadixPositionTable.closed0 x)(RadixPositionTable.closed0 y))[store t;store m;word(RadixPositionTable.start x);word(RadixPositionTable.finish x);word(RadixPositionTable.start y);word(RadixPositionTable.finish y)])o.
Theorem compare_sites {U:Set} w f t m u v0 x y(o:term label U):present t m u x->present t m v0 y->length u=w->length v0=w->
 RadixPositionScan.full f x->RadixPositionScan.full f y->exists d,RadixBackendWire.path pos table(input u v0 t m o)d d(answer t m x y o) /\d<=6*w+24*f+45.
Proof. intros X Y A B[Ix[Ex Nx]][Iy[Ey Ny]];destruct(@locate U t m u x(c First[word v0;o])X)as[a0[P C0]];
 set(k:=c(Second(RadixPositionTable.closed0 x))[word(RadixPositionTable.start x);word(RadixPositionTable.name x);word(RadixPositionTable.finish x);o]);destruct(@locate U t m v0 y k Y)as[a1[Q C1]];
 exists(a0+(1+(a1+(1+((2*length(RadixPositionTable.name x)+2)+1)))));split.
 - eapply RadixBackendWire.link;[exact P|];eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|];eapply RadixBackendWire.link;[exact Q|];eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|];eapply RadixBackendWire.link;[apply equal_bits;congruence|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity].
 - lia. Qed.
Print Assumptions compare_sites.
