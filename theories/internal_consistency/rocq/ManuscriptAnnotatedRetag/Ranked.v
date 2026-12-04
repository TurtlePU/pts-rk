(** Lift both signed children through the Church encoding of a product at
    its two actual rank codes. All receivers are the stage allocator's
    fixed receivers; their heights do not depend on either rank. *)
From Stdlib Require Import List Lia PeanoNat.
From ManuscriptUntaggedEquality Require Import Sites Congruence.
From ManuscriptUntaggedEquality Require ProductShell StageAllocation StagePrices.
From ManuscriptSourceSix Require SignedApplication ChurchCongruence Receiver.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticScopeViews ArithmeticBinaryConstructors
 ArithmeticModelCarrier ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ap:=TypingProgram.ap.
Local Abbreviation lam:=TypingProgram.lam.
Local Abbreviation dummy:=TypingProgram.dummy.
Local Abbreviation sc W R n t:=(fact R(Succ W)Scope[n;t]).
Local Abbreviation shift W R t x:=(fact R(Succ W)Shift[Zero;t;x]).
Local Abbreviation prefix:=ChurchCongruence.prefix.

Lemma fee G (full:bool) s side (fits:le G side s):
 le G (if full then ChurchCongruence.shell s side else SignedApplication.base s side)
      (it(StagePrices.levels full)s).
Proof.
 pose(a:=fun i=>if Nat.eqb i 0 then s else side).
 assert(fields:forall i,le G(a i)s)by(intro i;unfold a;destruct(Nat.eqb i 0);[apply reflexive|exact fits]).
 destruct full.
 - pose proof(ArithmeticTermTowerBounds.expression_bound (ChurchCongruence.shell(Var 0)(Var 1)) G a s fields)as paid.
   rewrite StagePrices.shell_sub in paid. eapply transitive;[exact paid|].
   apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia).
 - pose proof(ArithmeticTermTowerBounds.expression_bound (SignedApplication.base(Var 0)(Var 1)) G a s fields)as paid.
   rewrite StagePrices.base_sub in paid. eapply transitive;[exact paid|].
   apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia).
Qed.

Lemma visible G W R n i j x u (raw:derives G(model W R(Succ W)))
 (whole:derives G(sc W R n(TypingProgram.pi_code i j x u))):
 (derives G(sc W R n dummy)*derives G(sc W R(Succ n)(prefix i j))*
  derives G(sc W R(Succ n)(ap(prefix i j)x))*derives G(sc W R(Succ n)u))%type.
Proof.
 pose(shell:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode _ _ n dummy (ap(ap(prefix i j)x)u) raw whole).
 pose(body:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode _ _(Succ n)(ap(prefix i j)x)u raw(and_right _ _ _ shell)).
 pose(op:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode _ _(Succ n)(prefix i j)x raw(and_left _ _ _ body)).
 exact(and_left _ _ _ shell,and_left _ _ _ op,and_left _ _ _ body,and_right _ _ _ body).
Qed.

Theorem product G z R H P K n i j a b a' b' x y x' y' c d
 (p:=StageAllocation.params z R H P K) (bank:ProductShell.supply G p)
 (dom:derives G(answer(p 0)(p 1)c n a a'))
 (family:derives G(answer(p 0)(p 1)d(Succ n)b b'))
 (sx:derives G(shift(p 2)(p 3)a x))(sx':derives G(shift(p 2)(p 3)a' x'))
 (sy:derives G(shift(p 2)(p 3)(lam dummy b)y))(sy':derives G(shift(p 2)(p 3)(lam dummy b')y'))
 (sl:derives G(sc(p 2)(p 3)n(TypingProgram.pi_code i j x y)))
 (sr:derives G(sc(p 2)(p 3)n(TypingProgram.pi_code i j x' y'))):
 derives G(answer(p 15)(p 16)(lambda_bound(p 13))n
    (TypingProgram.pi_code i j x y)(TypingProgram.pi_code i j x' y')).
Proof.
 destruct bank as [raw receiving old abstracted shifted head body result incl ar af abstract_cap raw_cap shift_raw shift_six include_raw _ _ body_raw body_fee result_raw result_fee].
 destruct(visible _ _ _ _ _ _ _ _ raw sl)as [[[annotation pre] _] first].
 destruct(visible _ _ _ _ _ _ _ _ raw sr)as [[[_ _] second] _].
 assert(pr:le G(prefix i j)(p 9)).
 { eapply transitive;[exact(Payment.within _ _ _ _ _ 1 pre)|].
   apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia). }
 assert(prw:le G(SignedApplication.base(p 9)(prefix i j))(p 7)).
 { eapply transitive;[exact(fee _ false _ _ pr)|]. apply StagePrices.advance;abstract(vm_compute;lia). }
 assert(prv:le G(ChurchCongruence.shell(p 9)(prefix i j))(p 11)).
 { eapply transitive;[exact(fee _ true _ _ pr)|]. apply StagePrices.advance;abstract(vm_compute;lia). }
 pose(ab:=under_lambda G _ _ _ _ _ _ n d b b' old abstracted raw ar af annotation family).
 pose(op:=ProductShell.shifted G(p 0)(p 1)(p 2)(p 3)(p 6)(p 7)(p 8)(p 9)(p 10)
   n a a' x x' c old raw receiving shifted (transitive _ _ _ _ incl abstract_cap) raw_cap shift_raw shift_six sx sx' dom).
 pose(arg:=ProductShell.shifted G(p 4)(p 5)(p 2)(p 3)(p 6)(p 7)(p 8)(p 9)(p 10)
   n(lam dummy b)(lam dummy b')y y'(lambda_bound(p 0))
   abstracted raw receiving shifted abstract_cap raw_cap shift_raw shift_six sy sy' ab).
 eapply(ChurchCongruence.product_fields _ (p 9)(p 10)(p 11)(p 12)(p 13)(p 14)(p 15)(p 16)(p 7)(p 8)
   n i j x x' y y'(p 9)(p 9));first[assumption|eapply ArithmeticModelCarrier.original_fact;
   [exact include_raw|exact raw|exact receiving|assumption]].
Qed.
Print Assumptions product.
