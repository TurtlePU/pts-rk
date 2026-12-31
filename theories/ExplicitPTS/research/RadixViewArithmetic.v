From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector RAMPortInjection RAMPortGraph NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixRAMArithmetic RadixRAMTrie RadixPorts RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module R:=RadixPorts.
Module A:=RadixRAMArithmetic.
Module W:=RadixBackendWire.
(** Gaps retain their source cursor and two copies of their length.
    The extent accumulator consumes both inputs. The padding operation
    retains the power-of-two limit and the true unpadded extent. *)
Inductive op:Set:=Gap|Add|Pad.
Definition operation m:=match m with Add=>A.Plus|_=>A.Minus end.
Inductive cmd:Set:=Calc(m:op)(carry:bool)|Other(m:op)(carry a:bool)|Last(m:op)|Emit(m:op)(a b z:bool)|Result(m:op)
 |Marker(first:bool)|Copy(b first:bool)|Marked.
Inductive label:Set:=K(s:R.symbol)|C(s:cmd).
Definition pos k:=match k with K s=>R.positive s|C(Result _)|C Marked=>true|_=>false end.
Definition aux k:=match k with K s=>R.aux s|C(Calc _ _)|C(Other _ _ _)=>2|C(Result Add)=>1|C(Result _)|C Marked=>3|_=>1 end.
Definition c {U:Set} s(xs:list(term label U)):=node(C s)xs.
Definition k {U:Set} s(xs:list(term label U)):=node(K s)xs.
Definition z {U:Set}:term label U:=k R.EndKey[].
Definition bit {U:Set} b(x:term label U):=k(R.Digit b)[x].
Definition v:=@var label nat.
Definition calc {U:Set} m carry x y(o:term label U):=equation x(c(Calc m carry)[y;o]).
Definition outputs {X:Type} m(x y d:X):=match m with Gap=>[y;d;d]|Add=>[d]|Pad=>[x;y;d]end.
Definition emit m a b d:=match m with
 |Gap=>equation(c(Result Gap)[bit b(v 0);bit d(v 1);bit d(v 2)])(v 3)
 |Add=>equation(c(Result Add)[bit d(v 0)])(v 1)
 |Pad=>equation(c(Result Pad)[bit a(v 0);bit b(v 1);bit d(v 2)])(v 3)end.
Definition table(p n:label):option(graph label nat):=match p,n with
 |K(R.Digit a),C(Calc m carry)=>Some(equation(v 1)(c(Other m carry a)[v 0;v 2]))
 |K R.EndKey,C(Calc m _)=>Some(equation(v 0)(c(Last m)[v 1]))
 |K(R.Digit b),C(Other m carry a)=>Some(calc m(A.transfer(operation m)a b carry)(v 1)(v 0)(c(Emit m a b(A.outbit a b carry))[v 2]))
 |K R.EndKey,C(Last m)=>Some(equation(c(Result m)(outputs m z z z))(v 0))
 |C(Result Gap),C(Emit Gap a b d)=>Some(emit Gap a b d)
 |C(Result Add),C(Emit Add a b d)=>Some(emit Add a b d)
 |C(Result Pad),C(Emit Pad a b d)=>Some(emit Pad a b d)
 |K R.EndKey,C(Marker _)=>Some(equation(c Marked[z;z;z])(v 0))
 |K(R.Digit a),C(Marker first)=>Some(equation(v 0)(c(Marker false)[c(Copy a first)[v 1]]))
 |C Marked,C(Copy a first)=>Some(equation(c Marked[bit a(v 0);bit a(v 1);bit first(v 2)])(v 3))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?5)end.
Lemma local p n:checked p n=true.
Proof. destruct p as[p|p],n as[n|n];try reflexivity;destruct p,n;try reflexivity;repeat match goal with m:op|-_=>destruct m end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 5.
Proof. intros p n rhs T;pose proof(local p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as[[[[[L N] V] D] A0] Z];repeat split;auto using conservation,internal_ok. Qed.
Definition word {U:Set} bs:=rename K(@R.bits U bs).
Definition ret {U:Set} m x y d(o:term label U):=equation(c(Result m)(outputs m(word x)(word y)(word d)))o.
Ltac fire:=apply W.one,W.firing;reflexivity.
Ltac step1:=eapply W.link;[fire|].
Lemma scan {U:Set} m x:forall y carry low(o:term label U),length x=length y->W.path pos table(calc m carry(word x)(word y)o)
 (3*length x+2)(3*length x+2)(ret m x y(A.digits(A.arithmetic(operation m)x y carry low))o).
Proof. induction x as[|a x IH];intros[|b y]carry low o L;try discriminate.
 - eapply W.step with(v:=1)(n:=1)(w:=1);[apply W.firing;reflexivity|destruct m;fire].
 - injection L as L;replace(3*length(a::x)+2)with(1+(1+((3*length x+2)+1)))by(cbn[length];lia).
   step1;step1;eapply W.link;[apply (IH y _ (A.order low a b));exact L|destruct m;fire].
Qed.
Definition value m x y carry:=match m with Add=>x+y+Nat.b2n carry|_=>x-(y+Nat.b2n carry)end.
Definition fits m f x y carry:=x<2^f /\ y<2^f /\ match m with Add=>x+y+Nat.b2n carry<2^f|_=>y+Nat.b2n carry<=x end.
Theorem exact {U:Set} m f x y carry(o:term label U):fits m f x y carry->
 W.path pos table(calc m carry(word(digits f x))(word(digits f y))o)(3*f+2)(3*f+2)(ret m(digits f x)(digits f y)(digits f(value m x y carry))o).
Proof. intros[X[Y Space]];set(xs:=digits f x);set(ys:=digits f y);assert(L:length xs=length ys)by(unfold xs,ys;now rewrite !digits_length).
 set(a:=A.arithmetic(operation m)xs ys carry Eq);pose proof(@A.arithmetic_exact (operation m) xs ys carry Eq L)as[N[_ V]];fold a in N,V.
 assert(Lx:length xs=f)by apply digits_length;rewrite Lx in N,V.
 assert(Z:number(A.digits a)<2^f)by(rewrite <-N;apply word_range).
 assert(Val:number xs=x)by(apply digits_number,X);assert(ValY:number ys=y)by(apply digits_number,Y).
 assert(D:A.digits a=digits f(value m x y carry)).
 { apply RadixRAMTrie.digits_unique;[now rewrite N,digits_length|];rewrite digits_number by(destruct m;cbn[value]in *;lia).
   destruct m;cbn[operation A.numerical]in V;destruct(A.flags a);cbn[Nat.b2n value]in *;nia. }
 pose proof(@scan U m xs ys carry Eq o L)as P;rewrite Lx in P;fold a in P;now rewrite D in P. Qed.
Fixpoint flag n first:list bool:=match n with 0=>[]|S n=>first::flag n false end.
Lemma flag_digits f b:flag f b=digits f(Nat.b2n b).
Proof. revert b;induction f;intro b;destruct b;cbn [flag digits Nat.b2n];auto;f_equal;apply IHf with(b:=false). Qed.
Theorem marker {U:Set} bs first(o:term label U):W.path pos table(equation(word bs)(c(Marker first)[o]))(1+2*length bs)(1+2*length bs)
 (equation(c Marked[word bs;word bs;word(flag(length bs)first)])o).
Proof. revert first o;induction bs as[|a bs IH];intros;[fire|].
 replace(1+2*length(a::bs))with(1+((1+2*length bs)+1))by(cbn[length];lia);step1;eapply W.link;[apply(IH false)|fire]. Qed.
Print Assumptions exact.
Print Assumptions marker.
Print Assumptions signature.
