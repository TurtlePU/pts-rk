From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortTrace RAMPortInjection RAMPortGraft RAMPortRuleIntegrity NetNativeRules NetPortNative PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require Import RadixOperandScalar.
From PTSrk.ExplicitPTS.research Require RadixDepthMax RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module D:=RadixDepthMax.
Module W:=RadixBackendWire.
Inductive cmd:Set:=Cons|Nil|Flag(b:bool)|Reverse|Run|Header|Second(a:bool)|OpLo|OpHi(lo:bool)|Pop1(binder:bool)|Pop2(binder:bool)|Branch|Atom(idx carry:bool)|
 AtomBack(x y:bool)|AtomPair|AtomDone(a b:bool)|Drain|Drop|Done.
Inductive label:Set:=K(s:D.label)|C(s:cmd).
Definition pos k:=match k with K s=>D.pos s|C Cons|C Nil|C(Flag _)|C AtomPair|C Done=>true|_=>false end.
Definition aux k:=match k with K s=>D.aux s|C Nil=>0|C(Flag _)|C(Atom _ _)|C(AtomBack _ _)=>1|
 C Cons|C AtomPair|C Done|C Reverse=>2|C Drain=>3|C Run|C Drop=>4|C(Pop1 _)=>5|
 C(Pop2 _)|C Branch=>6|_=>5 end.
Definition v:=@var label nat.
Definition c {A:Set} s(xs:list(term label A)):=node(C s)xs.
Definition k {A:Set} s(xs:list(term label A)):=node(K s)xs.
Definition push {A:Set}(x xs:term label A):=c Cons[x;xs].
Definition bit {A:Set} b(x:term label A):=k(D.Bit b)[x].
Definition run {A:Set}(xs stk out flags o:term label A):=equation xs(c Run[stk;out;flags;o]).
Definition nil {A:Set}:term label A:=c Nil[].
Definition endword {A:Set}:term label A:=k D.End[].
Definition table(p n:label):option(graph label nat):= match n,p with
 |K n,K p=>option_map(place K)(D.table p n)
 |C Reverse,C Cons=>Some(equation(v 1)(c Reverse[push(v 0)(v 2);v 3]))
 |C Reverse,C Nil=>Some(run(v 0)nil nil nil(v 1))
 |C Run,C Cons=>Some(equation(v 0)(c Header[v 1;v 2;v 3;v 4;v 5]))
 |C Run,C Nil=>Some(equation(v 0)(c Drain[v 1;v 2;v 3]))
 |C Header,K(D.Bit b)=>Some(equation(v 0)(c(Second b)[v 1;v 2;v 3;v 4;v 5]))
 |C(Second a),K(D.Bit b)=>Some(if a&&b then equation(v 0)(c OpLo[v 1;v 2;v 3;v 4;v 5])
  else let idx:=negb a&&b in equation(v 0)(c(Atom idx true)[c(AtomDone a b)[v 1;v 2;v 3;v 4;v 5]]))
 |C(Atom idx carry),K(D.Bit x)=>Some(equation(v 0)(c(Atom idx(carry&&x))[c(AtomBack x(idx&&xorb x carry))[v 1]]))
 |C(Atom idx carry),K D.End=>Some(equation(c AtomPair[endword;bit(idx&&carry)endword])(v 0))
 |C(AtomBack x y),C AtomPair=>Some(equation(c AtomPair[bit x(v 0);bit y(v 1)])(v 2))
 |C(AtomDone a b),C AtomPair=>Some(run(v 2)(push(v 1)(v 3))(push(bit a(bit b(v 0)))(v 4))(c(Flag(a||negb b))[v 5])(v 6))
 |C OpLo,K(D.Bit a)=>Some(equation(v 0)(c(OpHi a)[v 1;v 2;v 3;v 4;v 5]))
 |C(OpHi a),K(D.Bit b)=>Some(equation(v 2)(c(Pop1(negb b))[bit true(bit true(bit a(bit b(v 0))));v 1;v 3;v 4;v 5]))
 |C(Pop1 b),C Cons=>Some(equation(v 1)(c(Pop2 b)[v 0;v 2;v 3;v 4;v 5;v 6]))
 |C(Pop2 b),C Cons=>Some(equation(v 2)(k(D.Read Eq b)[v 0;c Branch[v 1;v 3;v 4;v 5;v 6;v 7]]))
 |C Branch,K(D.Result _ z)=>Some(run(v 3)(push(v 0)(v 1))(push(v 2)(v 4))(c(Flag z)[v 5])(v 6))
 |C Drain,C Nil=>Some(equation(c Done[v 0;v 1])(v 2))
 |C Drain,C Cons=>Some(equation(v 0)(c Drop[v 1;v 2;v 3;v 4]))
 |C Drop,K(D.Bit _)=>Some(equation(v 0)(c Drop[v 1;v 2;v 3;v 4]))
 |C Drop,K D.End=>Some(equation(v 0)(c Drain[v 1;v 2;v 3]))
 |_,_=>None end.
Lemma inherited p n:table(K p)(K n)=option_map(place K)(D.table p n). Proof. reflexivity. Qed.
Definition checked p n:=match p,n with K _,K _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?8)end end.
Lemma local p n:checked p n=true.
Proof. destruct p as[p|p],n as[n|n];try reflexivity;destruct p,n;try reflexivity;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 8.
Proof. intros[p|p][n|n]g E.
 - rewrite inherited in E;destruct(D.table p n)as[z|]eqn:R;try discriminate;injection E as <-;
   destruct(@embedded _ _ K D.pos pos D.aux aux D.table 4 p n _ (fun _=>eq_refl)(fun _=>eq_refl)D.signature R)as[P[N[F[B[A L]]]]];repeat split;try assumption;lia.
 - pose proof(local(K p)(C n))as H;cbn [checked]in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as[[[[[L M] V] D0] A] Z];repeat split;auto using conservation,internal_ok.
 - destruct n;discriminate.
 - pose proof(local(C p)(C n))as H;cbn [checked]in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as[[[[[L M] V] D0] A] Z];repeat split;auto using conservation,internal_ok.
Qed.
Definition word {A:Set} bs:term label A:=rename K(D.word bs).
Fixpoint words {A:Set}(xs:list(list bool)):term label A:=match xs with []=>nil|x::tl=>push(word x)(words tl)end.
Fixpoint flags {A:Set}(xs:list bool):term label A:=match xs with []=>nil|b::tl=>c(Flag b)[flags tl]end.
Lemma ground {A B:Set} bs(f:A->term label B):sub_term f(rename K(@D.word A bs))=word bs.
Proof. induction bs;[reflexivity|change(bit a(sub_term f(rename K(D.word bs)))=bit a(word bs));now rewrite IHbs]. Qed.
Lemma maximum {A:Set} w l r b(o:term label A):l<2^w->r<2^w->
 let u:=Nat.max l(r-Nat.b2n b)in exists side,W.path pos table(equation(word(digits w l))(k(D.Read Eq b)[word(digits w r);o]))
 (3*w+2)(3*w+2)(equation(k(D.Result side(u=?0))[word(digits w u)])o).
Proof. intros L R u;destruct(@D.maximum unit w l r b(var tt)L R)as[side F];exists side.
 pose proof(@W.transferred _ _ _ _ K(fun _:unit=>o)D.pos pos D.table table(fun _=>eq_refl)inherited _ _ _ _ F)as Run.
 change(W.path pos table(equation(sub_term(fun _:unit=>o)(rename K(D.word(digits w l))))(k(D.Read Eq b)[sub_term(fun _:unit=>o)(rename K(D.word(digits w r)));o]))
 (3*w+2)(3*w+2)(equation(k(D.Result side(u=?0))[sub_term(fun _:unit=>o)(rename K(D.word(digits w u)))])o))in Run;
 now rewrite !ground in Run. Qed.
Ltac fire:=apply W.one,W.firing;reflexivity.
Ltac next:=eapply W.link;[fire|].
Definition leaf_value idx carry n:=if idx:bool then n+Nat.b2n carry else 0.
Lemma leaf_bit idx carry x n:leaf_value idx carry(bitnum x n)=bitnum(idx&&xorb x carry)(leaf_value idx(carry&&x)n).
Proof. destruct idx,carry,x;cbn[leaf_value andb xorb Nat.b2n bitnum];unfold bitnum;cbn;lia. Qed.
Lemma leaf {A:Set} bs:forall idx carry(o:term label A),W.path pos table(equation(word bs)(c(Atom idx carry)[o]))(2*length bs+1)(2*length bs+1)
 (equation(c AtomPair[word bs;word(digits(S(length bs))(leaf_value idx carry(number bs)))])o).
Proof. induction bs as[|x bs IH];intros.
 - destruct idx,carry;fire.
 - replace(2*length(x::bs)+1)with(1+((2*length bs+1)+1))by(cbn;lia).
   change(number(x::bs))with(bitnum x(number bs));rewrite leaf_bit;cbn [length];rewrite digits_bit;
   eapply W.step with(v:=1);[apply W.firing;reflexivity|];eapply W.link;[apply IH|fire].
Qed.
Print Assumptions maximum.
Print Assumptions leaf.
Print Assumptions signature.
