From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortTrace RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixOperandScalar.
From PTSrk.ExplicitPTS.research Require RadixBackendWire RadixOperandOwner.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module W:=RadixBackendWire.

(** A binder subtracts one from its right child's demand, saturating at zero.
    The final borrow selects the left operand, including when both are zero. *)
Fixpoint adjusted (borrow:bool)(ys:list bool):list bool:=
 match ys with []=>[]|b::tl=>xorb b borrow::adjusted(borrow&&negb b)tl end.
Fixpoint outgoing (borrow:bool)(ys:list bool):bool:=
 match ys with []=>borrow|b::tl=>outgoing(borrow&&negb b)tl end.
Definition choose c b xs ys:=outgoing b ys ||
 match total c(number xs)(number(adjusted b ys))with Lt=>false|_=>true end.
Definition chosen c b xs ys:=if choose c b xs ys then xs else adjusted b ys.
Definition zero(xs:list bool):=forallb negb xs.
Lemma adjusted_length b ys:length(adjusted b ys)=length ys.
Proof. revert b;induction ys;intros;cbn;auto. Qed.
Lemma ongoing b ys:outgoing b ys=true <-> b=true /\ number ys=0.
Proof. revert b;induction ys as[|x ys IH];intros b;[simpl;tauto|].
 cbn [outgoing number];rewrite IH,andb_true_iff,negb_true_iff;destruct x,b;cbn [Nat.b2n];intuition lia. Qed.
Lemma adjusted_value b ys:outgoing b ys=false ->number(adjusted b ys)=number ys-Nat.b2n b.
Proof. revert b;induction ys as[|x ys IH];intros b H;[destruct b;try discriminate;reflexivity|].
 cbn [outgoing]in H;cbn [number adjusted];rewrite IH by exact H.
 pose proof(ongoing(b&&negb x)ys)as Bound;rewrite H in Bound;destruct b,x;cbn [Nat.b2n andb negb xorb]in *;intuition lia. Qed.
Lemma head_choice c b x y xs ys:choose c b(x::xs)(y::ys)=choose(order c x(xorb y b))(b&&negb y)xs ys.
Proof. unfold choose;cbn [outgoing adjusted number];now rewrite order_digits. Qed.
Lemma chosen_max b xs ys:length xs=length ys->
 chosen Eq b xs ys=digits(length xs)(Nat.max(number xs)(number ys-Nat.b2n b)).
Proof. intro L;unfold chosen,choose;destruct(outgoing b ys)eqn:B.
 - apply ongoing in B as [-> E];rewrite E;cbn [orb Nat.b2n Nat.sub];rewrite Nat.max_0_r;apply eq_sym,RadixOperandOwner.canon.
 - cbn [orb];rewrite adjusted_value by assumption;unfold total;destruct(Nat.compare_spec(number xs)(number ys-Nat.b2n b)).
   + rewrite <-H,Nat.max_id;apply eq_sym,RadixOperandOwner.canon.
   + rewrite Nat.max_r by lia;rewrite <-(adjusted_value b ys B);rewrite L,<-adjusted_length with(b:=b);apply eq_sym,RadixOperandOwner.canon.
   + rewrite Nat.max_l by lia;apply eq_sym,RadixOperandOwner.canon.
Qed.
Lemma zero_value xs:zero xs=(number xs=?0).
Proof. induction xs as[|b xs IH];[reflexivity|];change(negb b&&zero xs=(bitnum b(number xs)=?0)).
 rewrite IH;unfold bitnum;destruct b;cbn [negb andb Nat.b2n];destruct(Nat.eqb_spec(number xs)0);subst;rewrite ?Nat.eqb_eq,?Nat.eqb_neq;try reflexivity;
 match goal with |- _=(?x=?0)=>symmetry;first[apply Nat.eqb_neq;lia|apply Nat.eqb_eq;lia]end. Qed.

Inductive label:Set:=Bit(b:bool)|End|Read(c:comparison)(borrow:bool)|Right(c:comparison)(borrow x:bool)|Rest|Back(x y:bool)|Result(left closed:bool).
Definition pos k:=match k with Bit _|End|Result _ _=>true|_=>false end.
Definition aux k:=match k with End=>0|Read _ _|Right _ _ _|Rest=>2|_=>1 end.
Definition v:=@var label nat.
Definition table(p n:label):option(graph label nat):= match p,n with
 |Bit x,Read c b=>Some(equation(v 1)(node(Right c b x)[v 0;v 2]))
 |Bit y,Right c b x=>let z:=xorb y b in Some(equation(v 1)(node(Read(order c x z)(b&&negb y))[v 0;node(Back x z)[v 2]]))
 |End,Read c b=>Some(equation(v 0)(node Rest[node(Result(b||match c with Lt=>false|_=>true end)true)[node End[]];v 1]))
 |End,Rest=>Some(equation(v 0)(v 1))
 |Result l z,Back x y=>let k:=if l then x else y in Some(equation(node(Result l(negb k&&z))[node(Bit k)[v 0]])(v 1))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?4)end.
Lemma local p n:checked p n=true.
Proof. destruct p,n;try reflexivity;repeat match goal with b:bool|-_=>destruct b|c:comparison|-_=>destruct c end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 4.
Proof. intros p n g E;pose proof(local p n)as H;unfold checked in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as[[[[[P0 N] F] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Fixpoint word {A:Set}(xs:list bool):term label A:=match xs with []=>node End[]|b::tl=>node(Bit b)[word tl]end.
Definition ticks(xs:list bool):=3*length xs+2.
Lemma execute {A:Set} xs:forall ys c b(o:term label A),length xs=length ys->
 let p:=choose c b xs ys in let u:=chosen c b xs ys in
 W.path pos table(equation(word xs)(node(Read c b)[word ys;o]))(ticks xs)(ticks xs)(equation(node(Result p(zero u))[word u])o).
Proof. induction xs as[|x xs IH];intros[|y ys]c b o L;cbn [length]in L;try discriminate;cbv zeta.
 - destruct b,c; (eapply W.step with(v:=1)(n:=1)(w:=1);[apply W.firing;reflexivity|apply W.one,W.firing;reflexivity]).
 - replace(ticks(x::xs))with(1+(1+(ticks xs+1)))by(unfold ticks;cbn;lia).
   eapply W.step with(v:=1);[apply W.firing;reflexivity|];eapply W.step with(v:=1);[apply W.firing;reflexivity|].
   eapply W.link;[apply IH;lia|]. unfold chosen;rewrite head_choice;destruct(choose(order c x(xorb y b))(b&&negb y)xs ys);
   apply W.one,W.firing;reflexivity.
Qed.
Theorem maximum {A:Set} w l r b(o:term label A):l<2^w->r<2^w->
 let u:=Nat.max l(r-Nat.b2n b)in exists side,
 W.path pos table(equation(word(digits w l))(node(Read Eq b)[word(digits w r);o]))
 (3*w+2)(3*w+2)(equation(node(Result side(u=?0))[word(digits w u)])o).
Proof. intros L R u.
 assert(F:chosen Eq b(digits w l)(digits w r)=digits w u).
 { rewrite chosen_max by now rewrite !digits_length. rewrite digits_length,!digits_number by assumption. reflexivity. }
 assert(Z:zero(digits w u)=(u=?0))by(rewrite zero_value,digits_number;[reflexivity|unfold u;lia]).
 pose proof(@execute A(digits w l)(digits w r)Eq b o ltac:(now rewrite !digits_length))as Run;cbv zeta in Run.
 rewrite F,Z in Run;unfold ticks in Run;rewrite digits_length in Run;eexists;exact Run. Qed.
Print Assumptions maximum.
Print Assumptions signature.
