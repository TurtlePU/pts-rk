From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetControl PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendStream RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive operation:Set:=Plus|Minus.
Definition outbit x y c:=xorb(xorb x y)c.
Definition transfer op x y c:=match op with Plus=>(x&&y)||(c&&(x||y))|Minus=>NetControl.borrow x y c end.
Definition order (low:comparison)(x y:bool):=if Bool.eqb x y then low else if x then Gt else Lt.
Definition terminal_order low a b:=match a?=b with Eq=>low|ord=>ord end.
Lemma next_order low x y a b:terminal_order low(Nat.b2n x+2*a)(Nat.b2n y+2*b)=terminal_order(order low x y)a b.
Proof. unfold order,terminal_order;destruct x,y;cbn[Nat.b2n Bool.eqb];repeat match goal with |-context[?p?=?q]=>destruct(Nat.compare_spec p q)end;auto;lia. Qed.
Record answer:=Answer{flags:bool;ordering:comparison;digits:list bool}.
Fixpoint arithmetic op (x y:list bool)c low:=match x,y with a::xs,b::ys=>
 let z:=arithmetic op xs ys(transfer op a b c)(order low a b)in Answer(flags z)(ordering z)(outbit a b c::digits z)
 |_,_=>Answer c low []end.
Definition numerical op n x y c z:=match op with Plus=>number(digits z)+2^n*Nat.b2n(flags z)=number x+number y+Nat.b2n c
 |Minus=>number(digits z)+number y+Nat.b2n c=number x+2^n*Nat.b2n(flags z)end.
Theorem arithmetic_exact op x:forall y c low,length x=length y->let z:=arithmetic op x y c low in
 length(digits z)=length x /\ordering z=terminal_order low(number x)(number y)/\ numerical op(length x)x y c z.
Proof.
 induction x as[|a xs IH];intros[|b ys]c low L;try discriminate;cbn zeta.
 - split;[reflexivity|split;[reflexivity|destruct op,c;reflexivity]].
 - injection L as L;specialize(IH ys(transfer op a b c)(order low a b)L);cbn[arithmetic];destruct(arithmetic op xs ys(transfer op a b c)(order low a b))as[k ord ds]eqn:R.
   destruct IH as[N[O V]];cbn[flags ordering digits]in N,O,V|-*;split;[cbn;lia|split;[cbn[number];now rewrite next_order|]].
   destruct op,a,b,c,k;cbn[numerical outbit transfer NetControl.borrow xorb orb andb negb digits flags Nat.b2n number length Nat.pow]in V|-*;lia.
Qed.
Inductive control:Set:=Calc(op:operation)(borrow:bool)(low:comparison)|Other(op:operation)(borrow:bool)(low:comparison)(a:bool)
 |Last(c:bool)(low:comparison)|Emit(a b v:bool)|Returned(c:bool)(cmp:comparison).
Inductive label:Set:=Old(s:RadixRAMPaths.label)|New(c:control).
Definition emb s:=Old(RadixRAMPaths.Old(RadixRAMLiteral.core(RadixRAMChild.Old s))).
Definition hd h:=emb(RadixRAMBuild.hd h).
Definition which s:=match s with Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old i))))))=>RadixBackendStream.head_at i|_=>None end.
Definition pos k:=match k with Old s=>RadixRAMPaths.pos s|New(Returned _ _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMPaths.aux s|New(Calc _ _ _)|New(Other _ _ _ _)=>2|New(Returned _ _)=>3|_=>1 end.
Definition word {A:Set} k:=rename Old(@RadixRAMPaths.word A k).
Definition ret {A:Set} c k z x y(o:term label A):=equation(node(New(Returned c k))[z;x;y])o.
Definition start {A:Set} op c k x y(o:term label A):=equation x(node(New(Calc op c k))[y;o]).
Definition fresh_rules p c:=let v:=@var label nat in match c with
 |Calc op k low=>match which p with Some E=>Some(equation(v 0)(node(New(Last k low))[v 1]))
  |Some(Digit a)=>Some(equation(v 1)(node(New(Other op k low a))[v 0;v 2]))|_=>None end
 |Other op k low a=>match which p with Some(Digit b)=>Some(start op(transfer op a b k)(order low a b)(v 1)(v 0)(node(New(Emit a b(outbit a b k)))[v 2]))|_=>None end
 |Last k low=>match which p with Some E=>Some(ret k low(node(hd E)[])(node(hd E)[])(node(hd E)[])(v 0))|_=>None end
 |Emit a b d=>match p with New(Returned carry cmp)=>Some(ret carry cmp(node(hd(Digit d))[v 0])(node(hd(Digit a))[v 1])(node(hd(Digit b))[v 2])(v 3))|_=>None end
 |Returned _ _=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMPaths.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMPaths.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?8)end.
Lemma known h p:which p=Some h->p=hd h.
Proof. destruct p as[[[[[[[s|s]|s]|s]|s]|s]|s]|s];try discriminate;intro E0;change(RadixBackendStream.head_at s=Some h)in E0.
 apply RadixBackendStream.known_data in E0;subst;reflexivity. Qed.
Lemma local_rows p c:tested p c=true.
Proof. destruct c;unfold tested,fresh_rules;try match goal with |-context[which p]=>destruct(which p)eqn:K;[apply known in K;subst;destruct h|]end;try reflexivity.
 destruct p as[p|k];[reflexivity|destruct k;reflexivity]. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMPaths.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMPaths.pos pos RadixRAMPaths.aux aux RadixRAMPaths.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMPaths.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.
Theorem execute {A:Set} op x:forall y c low(o:term label A),length x=length y->let z:=arithmetic op x y c low in
 W.path pos table(start op c low(word x)(word y)o)(3*length x+2)(3*length x+2)(ret(flags z)(ordering z)(word(digits z))(word x)(word y)o).
Proof. induction x as[|a xs IH];intros[|b ys]c low o L;try discriminate;cbn zeta.
 - eapply W.step with(v:=1);[apply W.firing;reflexivity|apply W.one,W.firing;reflexivity].
 - injection L as L;pose proof(IH ys(transfer op a b c)(order low a b)(node(New(Emit a b(outbit a b c)))[o])L)as P.
   replace(3*length(a::xs)+2)with(1+(1+((3*length xs+2)+1)))by(cbn[length];lia);cbn[arithmetic].
   do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[exact P|apply W.one,W.firing;reflexivity].
Qed.
Definition controls:=flat_map(fun b=>flat_map(fun cmp=>[Last b cmp;Returned b cmp]++flat_map(fun op=>[Calc op b cmp;Other op b cmp false;Other op b cmp true])[Plus;Minus])[Eq;Lt;Gt])[false;true]++
 flat_map(fun a=>flat_map(fun b=>[Emit a b false;Emit a b true])[false;true])[false;true].
Definition labels:=map Old RadixRAMPaths.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMPaths.finite_signature|right;apply in_map];destruct c;repeat match goal with b:bool|-_=>destruct b|q:comparison|-_=>destruct q|op:operation|-_=>destruct op end;cbn;tauto. Qed.
Print Assumptions arithmetic_exact.
Print Assumptions execute.
Print Assumptions finite_signature.
Print Assumptions signature.
