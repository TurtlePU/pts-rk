From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals RAMPortGraph RAMPortTrace RAMPortInjection RAMPortGraft RAMPortRuleIntegrity NetNativeRules NetPortNative PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require Import RadixOperandEvents RadixOperandScalar.
From PTSrk.ExplicitPTS.research Require RadixOperandScalarPorts RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module X:=RadixOperandScalarPorts. Module W:=RadixBackendWire.
Inductive cmd:Set:=Run|Emit|Row(k:form)|Shift(enter:bool)|EndEvents|Cons|Nil|
 Adjust(inc carry:bool)|Prepend(b:bool)|Adjusted|Continue|Clear.
Inductive symbol:Set:=Alu(k:X.symbol)|C(c:cmd).
Definition pos k:=match k with Alu x=>X.pos x|C(Row _)|C(Shift _)|C EndEvents|C Cons|C Nil|C Adjusted=>true|_=>false end.
Definition aux k:=match k with Alu x=>X.aux x|C Run|C Emit|C Continue=>3|C(Row _)|C Cons|C Clear=>2|C EndEvents|C Nil=>0|_=>1 end.
Definition v:=@var symbol nat.
Definition c {A:Set} k(xs:list(term symbol A)):=node(C k)xs.
Definition bit {A:Set} b(t:term symbol A):=node(Alu(X.Bit b))[t].
Definition endword {A:Set}:term symbol A:=node(Alu X.End)[].
Definition next inc carry b:=carry&&(if inc:bool then b else negb b).
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |Alu x,Alu y=>option_map(place Alu)(X.table x y)
 |C(Row k),C Run=>Some(equation(v 2)(node(Alu(X.Read(X.initial k)))[v 0;c Emit[v 1;v 3;v 4]]))
 |Alu(X.Return(Head lo hi _)),C Emit=>Some(equation(v 2)(c Run[v 0;c Cons[bit lo(bit hi(v 1));v 3];v 4]))
 |C(Shift enter),C Run=>Some(equation(v 1)(c(Adjust(negb enter)true)[c Continue[v 0;v 2;v 3]]))
 |C EndEvents,C Run=>Some(equation(v 0)(c Clear[v 1;v 2]))
 |Alu X.End,C(Adjust _ _)=>Some(equation(c Adjusted[endword])(v 0))
 |Alu(X.Bit b),C(Adjust inc carry)=>Some(equation(v 0)(c(Adjust inc(next inc carry b))[c(Prepend(xorb b carry))[v 1]]))
 |C Adjusted,C(Prepend b)=>Some(equation(c Adjusted[bit b(v 0)])(v 1))
 |C Adjusted,C Continue=>Some(equation(v 1)(c Run[v 0;v 2;v 3]))
 |Alu X.End,C Clear=>Some(equation(v 0)(v 1))
 |Alu(X.Bit _),C Clear=>Some(equation(v 0)(c Clear[v 1;v 2]))
 |_,_=>None end.
Definition tested p n:=match p,n with Alu _,Alu _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?5)end end.
Lemma all_rows p n:tested p n=true. Proof. destruct p as [p|p],n as [n|n];try reflexivity;destruct p,n;try destruct h;reflexivity. Qed.
Lemma alu_table p n:table(Alu p)(Alu n)=option_map(place Alu)(X.table p n). Proof. destruct p;try destruct h;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 5.
Proof. intros p n g E;pose proof(all_rows p n)as H;destruct p as [p|p],n as [n|n].
 { rewrite alu_table in E;destruct(X.table p n)eqn:Z;try discriminate;injection E as <-;
   destruct(@embedded _ _ Alu X.pos pos X.aux aux X.table 4 p n _ (fun _=>eq_refl)(fun _=>eq_refl)X.signature Z)as [P [N [F [B [A L]]]]];repeat split;try assumption;lia. }
 all:cbn [tested]in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as [[[[[P0 N] F] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition bytes {A:Set}(xs:list bool):term symbol A:=rename Alu(X.word xs).
Lemma ground {A B:Set}(f:A->term symbol B)xs:sub_term f(bytes xs)=bytes xs.
Proof. induction xs;[reflexivity|];change(bit a(sub_term f(bytes xs))=bit a(bytes xs));now rewrite IHxs. Qed.
Definition run_scalar {A:Set} k d p(o:term symbol A):=equation(bytes d)(node(Alu(X.Read(X.initial k)))[bytes p;o]).
Definition returned {A:Set} h d vs(o:term symbol A):=equation(node(Alu(X.Return h))[bytes d;bytes vs])o.
Lemma scalar_trace {A:Set} k d p(o:term symbol A):length p<=length d->
 let h:=mode k(number p?=number d)in
 W.path pos table(run_scalar k d p o)(X.cycles d)(X.cycles d)
 (returned h d(payload h(fun t=>digits(length d)(delta t(number p)true true(code k))))o).
Proof. intro L;pose proof(@X.compile unit k d p(var tt)L)as R;cbn zeta in *.
 pose proof(@W.transferred _ _ _ _ Alu (fun _:unit=>o) X.pos pos X.table table(fun _=>eq_refl)alu_table _ _ _ _ R)as H.
 change(W.path pos table(equation(sub_term(fun _:unit=>o)(bytes d))(node(Alu(X.Read(X.initial k)))[sub_term(fun _:unit=>o)(bytes p);o]))(X.cycles d)(X.cycles d)
 (equation(node(Alu(X.Return(mode k(number p?=number d))))[sub_term(fun _:unit=>o)(bytes d);
 sub_term(fun _:unit=>o)(bytes(payload(mode k(number p?=number d))(fun t=>digits(length d)(delta t(number p)true true(code k)))))])o))in H;
 now rewrite !ground in H. Qed.
Definition amt inc carry n:=if inc:bool then n+Nat.b2n carry else n-Nat.b2n carry.
Lemma amt_bit inc carry x n:(inc=false->carry=true->0<bitnum x n)->
 amt inc carry(bitnum x n)=bitnum(xorb x carry)(amt inc(next inc carry x)n).
Proof. destruct inc,carry,x;cbn [next amt bitnum Nat.b2n xorb andb negb];intro P;unfold bitnum in *;simpl in *;try lia;specialize(P eq_refl eq_refl);lia. Qed.
Definition moves (d:list bool):=2*length d+1.
Lemma adjust {A:Set} d:forall inc carry(o:term symbol A),(inc=false->carry=true->0<number d)->
 W.path pos table(equation(bytes d)(c(Adjust inc carry)[o]))(moves d)(moves d)
 (equation(c Adjusted[bytes(digits(length d)(amt inc carry(number d)))])o).
Proof. induction d as [|x d IH];intros;[apply W.one,W.firing;reflexivity|].
 replace(moves(x::d))with(1+(moves d+1))by(unfold moves;cbn [length];lia).
 change(number(x::d))with(bitnum x(number d))in *;cbn [length];rewrite amt_bit,digits_bit by assumption.
 eapply W.step;[apply W.firing;reflexivity|];eapply W.link;[apply IH|apply W.one,W.firing;reflexivity].
 intros ->;unfold next;rewrite andb_true_iff;intros [Y N];apply negb_true_iff in N;specialize(H eq_refl Y);rewrite N in H;unfold bitnum in H;cbn [Nat.b2n]in H;lia.
Qed.
Lemma clear {A:Set} d(s o:term symbol A):W.path pos table(equation(bytes d)(c Clear[s;o]))(S(length d))(S(length d))(equation s o).
Proof. induction d;[apply W.one,W.firing;reflexivity|cbn [length];eapply W.step with(v:=1);[apply W.firing;reflexivity|exact IHd]]. Qed.
Print Assumptions adjust.
Fixpoint tape {A:Set}(es:list event):term symbol A:=match es with []=>c EndEvents[]|Move b::tl=>c(Shift b)[tape tl]
 |Atom k p::tl=>c(Row k)[bytes p;tape tl]end.
Fixpoint output {A:Set} w(ts:list token)(tl:term symbol A):term symbol A:=match ts with []=>tl|t::rest=>
 c Cons[bytes(digits(S(S w))(token_word t));output w rest tl]end.
Definition start {A:Set} w es d ts(tl o:term symbol A):=equation(tape es)(c Run[bytes d;output w ts tl;o]).
Fixpoint safe w es k:Prop:=match es with []=>True|Move true::tl=>0<k /\safe w tl(pred k)|
 Move false::tl=>S k<2^w /\safe w tl(S k)|Atom _ p::tl=>length p<=w /\safe w tl k end.
Fixpoint cost (w:nat)(es:list event):=match es with []=>1+S w|Move _::tl=>1+((2*w+1)+(1+cost w tl))|
 Atom _ _::tl=>1+((3*w+2)+(1+cost w tl))end.
Theorem evaluate {A:Set} es w:forall d ts(tl o:term symbol A),length d=w->number d<2^w->safe w es(number d)->
 W.path pos table(start w es d ts tl o)(cost w es)(cost w es)
 (equation(output w(snd(read_rev es(number d)ts))tl)o).
Proof.
 induction es as [|[k p|enter] es IH];intros d ts tl o L Bound OK.
 - cbn [cost read_rev snd];eapply W.step;[apply W.firing;reflexivity|];rewrite <-L;apply clear.
 - cbn [safe]in OK;destruct OK as [Small OK];cbn [cost read_rev].
   eapply W.step;[apply W.firing;reflexivity|].
   assert(Q:length p<=length d)by lia.
   pose proof(@scalar_trace A k d p (c Emit[tape es;output w ts tl;o])Q)as R;cbn zeta in R.
   unfold X.cycles in R;rewrite L in R;eapply W.link;[exact R|].
   eapply W.step with(u:=start w es d(one(number d)k p::ts)tl o);[|now apply IH].
   unfold start;change(output w (one(number d)k p::ts)tl)with(c Cons[bytes(digits(S(S w))(token_word(one(number d)k p)));output w ts tl]);rewrite <-encoded;unfold scalar;destruct(mode k(number p?=number d))as [a b t];cbn [payload wrapped];
   apply W.firing;reflexivity.
 - cbn [cost read_rev];destruct enter;cbn [safe]in OK;destruct OK as [B OK].
   all:eapply W.step;[apply W.firing;reflexivity|].
   + pose proof(@adjust A d false true(c Continue[tape es;output w ts tl;o])(fun _ _=>B))as R.
     unfold moves in R;rewrite L in R;change(amt false true(number d))with(number d-1)in R;
     replace(number d-1)with(pred(number d))in R by lia;eapply W.link;[exact R|].
     eapply W.step;[apply W.firing;reflexivity|].
     pose proof(IH (digits w(pred(number d)))ts tl o (digits_length _ _))as I;rewrite digits_number in I by lia;apply I;auto;lia.
   + pose proof(@adjust A d true true(c Continue[tape es;output w ts tl;o])(fun E=>ltac:(discriminate)))as R.
     unfold moves in R;rewrite L in R;change(amt true true(number d))with(number d+1)in R;
     replace(number d+1)with(S(number d))in R by lia;eapply W.link;[exact R|].
     eapply W.step;[apply W.firing;reflexivity|].
     pose proof(IH (digits w(S(number d)))ts tl o (digits_length _ _))as I;rewrite digits_number in I by lia;apply I;auto.
Qed.
Lemma work w es:cost w es <= (3*w+4)*length es+(w+2).
Proof. induction es as [|[] es IH];cbn [cost length];nia. Qed.
Print Assumptions evaluate.
