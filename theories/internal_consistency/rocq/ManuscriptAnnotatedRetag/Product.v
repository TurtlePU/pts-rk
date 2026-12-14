(** Install the two erase_pi rows and the product equation in the same
    receiver. The rank numerals and their Church markers are arbitrary. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedRetag Require Ranked.
From ManuscriptFinalConv Require Evidence.
From ManuscriptArithmeticElaboration Require NumericFormation.
From ManuscriptUntaggedEquality Require Import Sites.
From ManuscriptUntaggedEquality Require StageAllocation StagePrices ProductShell.
From AgreementIntegration Require AgreementRebase.
From ManuscriptArithmeticTyping Require TypingProgram TypingRows.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticTypedVariable.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation er V H n t x:=(rr V H Code[n;t;x]).
Local Abbreviation prod:=TypingProgram.prod.
Local Abbreviation church:=TypingProgram.pi_code.
Local Abbreviation lam:=TypingProgram.lam.
Local Abbreviation dummy:=TypingProgram.dummy.
Local Abbreviation plus:=TypingProgram.plus3.
Local Abbreviation shift W R t x:=(rr W R Shift[Zero;t;x]).
Local Abbreviation params:=StageAllocation.params.

Lemma instance a :
 subst_term a(NumericFormation.request TypingProgram.erase_pi)=
 EquationProgram.request(TypingProgram.head_row TypingProgram.erase_pi a).
Proof.
 change (subst_term a(invoke Code[Var 0;prod(Var 1)(Var 2)(Var 3)(Var 4);
   church(Var 7)(Var 8)(Var 11)(Var 12)])=invoke Code[a 0;prod(a 1)(a 2)(a 3)(a 4);
   church(a 7)(a 8)(a 11)(a 12)]).
 rewrite ArithmeticCallSyntax.invoke_subst;cbn [map].
 unfold prod,church,TypingProgram.tuple,TypingProgram.lam,TypingProgram.ap,TypingProgram.var,
     TypingProgram.dummy,TypingProgram.sort.
 repeat first[rewrite ArithmeticContextInsertionSyntax.binary_subst|rewrite ArithmeticTypedVariable.unary_subst|
  rewrite TypingRows.nat_sub]. reflexivity.
Qed.

Section Node.
Context (G:list formula)(z R:term)(H:nat->term)(P:term)(K:nat->term).
Let p:=params z R H P K.
Context (n i j I J high_i high_j:term)(bank:ProductShell.supply G p).
Context (ni:derives G(rr(p 2)(p 3)Natural[i;I])) (nj:derives G(rr(p 2)(p 3)Natural[j;J]))
 (hi:derives G(rr(p 2)(p 3)Natural[high_i;plus I])) (hj:derives G(rr(p 2)(p 3)Natural[high_j;plus J])).
Let old:=ProductShell.raw_model _ _ bank.
Let dst:=ProductShell.receiving_raw _ _ bank.
Let fresh:=ProductShell.result_model _ _ bank.
Local Definition raw_copy:=fun op xs=>ArithmeticModelCarrier.original_fact G(p 2)(p 7)(p 3)(p 8) op xs
   (ProductShell.include_raw _ _ bank)old dst.

Lemma code A B a b x y
 (domain:derives G(er(p 0)(p 1)n A a))(body:derives G(er(p 0)(p 1)(Succ n)B b))
 (sx:derives G(shift(p 2)(p 3)a x))(sy:derives G(shift(p 2)(p 3)(lam dummy b)y)):
 derives G(er(p 15)(p 16)n(prod i j A B)(church high_i high_j x y)).
Proof.
 pose(args:=NumericFormation.registers[n;i;j;A;B;I;J;high_i;high_j;a;b;x;y]).
 pose(grow:=ArithmeticTermTowerBounds.increasing StagePrices.result G z).
 pose(cap:=ArithmeticTermTowerBounds.increasing 512 G z).
 pose(copy:=fun xs=>AgreementRebase.store G (p 2)(p 3)(p 0)(p 1)(p 7)(p 8)(p 15)(p 16) Code xs
  old dst(ProductShell.include_raw _ _ bank)(ProductShell.old_model _ _ bank)fresh grow).
 assert(fit:forall k,le G(args k)(p 2)).
 { intro k;do 13(destruct k as [|k];[unfold args,NumericFormation.registers;cbn[nth];first[
     exact(Payment.within _ _ _ _ _ 0 ni)|exact(Payment.within _ _ _ _ _ 1 ni)|
     exact(Payment.within _ _ _ _ _ 0 nj)|exact(Payment.within _ _ _ _ _ 1 nj)|
     exact(Payment.within _ _ _ _ _ 0 hi)|exact(Payment.within _ _ _ _ _ 0 hj)|
     exact(Payment.within _ _ _ _ _ 2 sx)|exact(Payment.within _ _ _ _ _ 2 sy)|
     eapply transitive;[first[exact(Payment.within _ _ _ _ _ 0 domain)|exact(Payment.within _ _ _ _ _ 1 domain)|
     exact(Payment.within _ _ _ _ _ 2 domain)|exact(Payment.within _ _ _ _ _ 1 body)|exact(Payment.within _ _ _ _ _ 2 body)]|exact cap]]|]).
   destruct k;apply zero. }
 assert(bill:le G(NumericFormation.width TypingProgram.erase_pi(p 2))(p 15)).
 { apply StagePrices.advance;abstract(vm_compute;lia). }
 eapply (TypingRows.install _ _ _ _ _ TypingProgram.erase_pi args).
 - exact fresh.
 - intros k _;exact(transitive _ _ _ _ (fit k)(NumericFormation.within _ _ _ _ bill)).
 - exact(and_intro _ _ _ (copy _ domain)(and_intro _ _ _(copy _ body)(eq_reflexivity _ _))).
 - repeat first[exact(raw_copy _ _ ni)|exact(raw_copy _ _ nj)|exact(raw_copy _ _ hi)|
    exact(raw_copy _ _ hj)|exact(raw_copy _ _ sx)|exact(raw_copy _ _ sy)|apply eq_reflexivity|apply and_intro].
 - apply eq_reflexivity.
 - rewrite <-(instance args). exact(NumericFormation.price G TypingProgram.erase_pi args (p 2)(p 15) fit bill).
Qed.

Theorem from_rows A A' B B' a a' b b' x x' y y' cp cq ep eqb
 (dom:derives G(Evidence.rows(p 0)(p 1)cp n A A' a a' ep))
 (body:derives G(Evidence.rows(p 0)(p 1)cq(Succ n)B B' b b' eqb))
 (sx:derives G(shift(p 2)(p 3)a x))(sx':derives G(shift(p 2)(p 3)a' x'))
 (sy:derives G(shift(p 2)(p 3)(lam dummy b)y))(sy':derives G(shift(p 2)(p 3)(lam dummy b')y'))
 (sl:derives G(rr(p 2)(p 3)Scope[n;church high_i high_j x y]))
 (sr:derives G(rr(p 2)(p 3)Scope[n;church high_i high_j x' y'])):
 derives G(Evidence.packet(p 15)(p 16)(p 15)n(prod i j A B)(prod i j A' B')).
Proof.
 pose(left:=code _ _ _ _ _ _ (and_left _ _ _ dom)(and_left _ _ _ body)sx sy).
 pose(d:=and_right _ _ _ dom). pose(b0:=and_right _ _ _ body).
 pose(right:=code _ _ _ _ _ _ (and_left _ _ _ d)(and_left _ _ _ b0)sx' sy').
 pose(ed:=and_right _ _ _ d). pose(eb:=and_right _ _ _ b0).
 pose(dsum:=Sites.put G _ _ cp n a a' ep(and_right _ _ _ ed)(and_left _ _ _ ed)).
 pose(bsum:=Sites.put G _ _ cq(Succ n)b b' eqb(and_right _ _ _ eb)(and_left _ _ _ eb)).
 pose(out:=Ranked.product G z R H P K n high_i high_j a b a' b' x y x' y' cp cq bank dsum bsum sx sx' sy sy' sl sr).
 eapply(Sites.take _ _ _ _ _ _ _ _ out);intros F f key m _ row.
 rewrite Evidence.moved. pose proof(m _ left)as L;pose proof(m _ right)as R0;rewrite fact_rename in L,R0;cbn[map]in L,R0.
 exact(Evidence.put _ _ _ _ _ _ _ _ _ key L R0 row(Payment.within _ _ _ _ _ 1 row)).
Qed.
End Node.
Print Assumptions from_rows.
