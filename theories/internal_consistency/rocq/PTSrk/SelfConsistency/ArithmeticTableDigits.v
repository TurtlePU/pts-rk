(** Arithmetic coding of finite trace tables. A digit is described solely by
    addition, multiplication, exponentiation and order, with explicit quotients
    and remainders. No table lookup predicate is added to the language. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTraceSyntax.
Import ListNotations.
Module ArithmeticTableDigits.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ArithmeticTraceSyntax.ArithmeticTraceSyntax.
Definition digit T b i:=(T/2^(b*i)) mod (2^b).
Definition digit_relation T b i x:=exists q r k,
 T=2^(b*i)*q+r /\ r<2^(b*i) /\ q=2^b*k+x /\ x<2^b.
Lemma power_positive n:0<2^n.
Proof. induction n;cbn [Nat.pow];lia. Qed.
Lemma digit_relation_exact T b i x:digit_relation T b i x<->digit T b i=x.
Proof.
 split.
 - intros[q[r[k[ET[HR[EQ HX]]]]]].
   unfold digit;assert(E:T/2^(b*i)=q)by(symmetry;eapply Nat.div_unique;[exact HR|lia]).
   rewrite E;symmetry;exact(Nat.mod_unique q(2^b)k x HX EQ).
 - intro E;exists(T/2^(b*i)),(T mod 2^(b*i)),((T/2^(b*i))/2^b).
   pose proof(power_positive(b*i))as HP;pose proof(power_positive b)as HB.
   pose proof(Nat.div_mod T(2^(b*i))ltac:(lia))as HT.
   pose proof(Nat.div_mod(T/2^(b*i))(2^b)ltac:(lia))as HQ.
   pose proof(Nat.mod_upper_bound T(2^(b*i))ltac:(lia))as HR.
   pose proof(Nat.mod_upper_bound(T/2^(b*i))(2^b)ltac:(lia))as HX.
   unfold digit in E;repeat split;lia.
Qed.
Definition up3:=rename_term(fun i=>3+i).
Definition digit_formula T b i x:=
 TEx(TEx(TEx(TAnd(TEq(up3 T)(Add(Mul(Exp(Mul(up3 b)(up3 i)))(Var 2))(Var 1)))
 (TAnd(TLe(Succ(Var 1))(Exp(Mul(up3 b)(up3 i))))
 (TAnd(TEq(Var 2)(Add(Mul(Exp(up3 b))(Var 0))(up3 x)))
 (TLe(Succ(up3 x))(Exp(up3 b)))))))).
Lemma up3_value t v q r k:term_value(extend k(extend r(extend q v)))(up3 t)=term_value v t.
Proof. unfold up3;rewrite rename_term_value;reflexivity. Qed.
Theorem digit_formula_exact T b i x v:
 holds v(functional(digit_formula T b i x))<->
 digit_relation(term_value v T)(term_value v b)(term_value v i)(term_value v x).
Proof.
 unfold digit_formula,digit_relation;cbn [functional holds term_value];
 split;intros[q[r[k H]]];exists q,r,k;
 rewrite !up3_value in *;cbn [extend] in *;tauto.
Qed.
Fixpoint pack B xs:=match xs with []=>0|x::xs=>x+B*pack B xs end.
Lemma pack_append B xs ys:pack B(xs++ys)=pack B xs+B^length xs*pack B ys.
Proof. induction xs;cbn [pack length List.app Nat.pow];nia. Qed.
Lemma pack_bound B xs:Forall(fun x=>x<B)xs->pack B xs<B^length xs.
Proof.
 intro H;induction H;cbn [pack length Nat.pow];[lia|].
 nia.
Qed.
Theorem packed_digit B xs i:0<B->Forall(fun x=>x<B)xs->i<length xs->
 exists q r k,pack B xs=B^i*q+r /\ r<B^i /\ q=B*k+nth i xs 0.
Proof.
 intros HB HX;revert i;induction HX as[|x xs Hx HX IH];intros[|i]Hi;cbn [length] in Hi;try lia.
 - exists(pack B(x::xs)),0,(pack B xs);cbn [Nat.pow pack nth];nia.
 - destruct(IH i ltac:(lia))as[q[r[k[ET[HR EQ]]]]].
   exists q,(x+B*r),k;cbn [pack nth Nat.pow];split;[nia|];split;nia.
Qed.
Theorem pack_table xs:
 exists T b,forall i,i<length xs->digit T b i=nth i xs 0.
Proof.
 set(b:=S(fold_right Nat.max 0 xs)).
 assert(HN:forall x,In x xs->x<b).
 { unfold b;induction xs;cbn [In fold_right];[tauto|intros x[<-|H];[lia|specialize(IHxs x H);lia]]. }
 assert(HB:forall n,n<2^(S n)).
 { induction n;cbn [Nat.pow] in *;lia. }
 assert(HX:Forall(fun x=>x<2^b)xs).
 { apply Forall_forall;intros x Hx;specialize(HN x Hx);unfold b;specialize(HB(fold_right Nat.max 0 xs));lia. }
 exists(pack(2^b)xs),b;intros i Hi;apply digit_relation_exact.
 destruct(packed_digit(2^b)xs i(power_positive b)HX Hi)as[q[r[k[ET[HR EQ]]]]].
 exists q,r,k;rewrite <-Nat.pow_mul_r in ET,HR;repeat split;try assumption.
 apply Forall_forall with(x:=nth i xs 0)in HX;[exact HX|apply nth_In;exact Hi].
Qed.
End ArithmeticTableDigits.
Print Assumptions ArithmeticTableDigits.digit_formula_exact.
Print Assumptions ArithmeticTableDigits.pack_table.
