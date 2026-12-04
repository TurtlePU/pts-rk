(** Lift the signed body in the prescribed receiver. The two domain
    annotations of the written full lambdas can differ. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalConv Require Evidence.
From ManuscriptOuterNodes Require Lift ErasedLambda.
From ManuscriptPricedLift Require Endpoint.
From ManuscriptCompactGuards Require Guards.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Local Abbreviation lam:=(binary TLam).
Lemma price G b:le G(Lift.cap b)(it 384 b).
Proof. eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound (Lift.cap(Var 0)) G(fun _=>b)b(fun _=>reflexive _ _))|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. Qed.
Theorem write G W R V H n A B l r X Y x y u v p b z
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (lhs:derives G(fact H(Succ V)Code[n;X;x]))(rhs:derives G(fact H(Succ V)Code[n;Y;y]))
 (L:derives G(Eq(lam A l)X))(R0:derives G(Eq(lam B r)Y))
 (body:derives G(Evidence.rows V H b(Succ n)l r u v p))
 (depth:le G n b)(fee:le G(it 674 b)z)(ow:le G z W)(ov:le G z V):
 derives G(Evidence.packet V H z n X Y).
Proof.
 pose(a:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(ArithmeticEquality.symmetry _ _ _ L)(eq_reflexivity _ _)lhs).
 pose(b0:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(ArithmeticEquality.symmetry _ _ _ R0)(eq_reflexivity _ _)rhs).
 pose(xeq:=ErasedLambda.lambda_value _ _ _ _ _ _ _ _ _ _ six raw a(and_left _ _ _ body)).
 pose(yeq:=ErasedLambda.lambda_value _ _ _ _ _ _ _ _ _ _ six raw b0(and_left _ _ _(and_right _ _ _ body))).
 pose(key:=and_right _ _ _(and_right _ _ _(and_right _ _ _ body))).
 pose(bill:=price G b).
 assert(geom:le G(Guards.width(it 384 b))z).
 { unfold Guards.width;rewrite <-ArithmeticTermTowerBounds.iterate_add;exact fee. }
 pose(lift:=Lift.run G W R V H(it 384 b)n u v p b raw six(and_left _ _ _(and_right _ _ _(and_right _ _ _ body)))
  (transitive _ _ _ _ key(ArithmeticTermTowerBounds.increasing 2 G b))(transitive _ _ _ _ geom ow)
  (transitive _ _ _ _ geom ov)(transitive _ _ _ _ depth(ArithmeticTermTowerBounds.increasing 384 G b))bill).
 eapply(Endpoint.open_answer _ _ _ _ _ _ _ _ lift);intros J f m e h path;rewrite Evidence.moved.
 pose proof(m _ lhs)as l0;pose proof(m _ rhs)as r0;rewrite fact_rename in l0,r0.
 eapply Evidence.put;[exact l0|exact r0| |].
 - eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|exact(m _ xeq)|exact(m _ yeq)|exact path].
 - exact(transitive _ _ _ _ h(m _ (transitive _ _ _ _ bill(transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 384 674 ltac:(lia) G b)fee)))).
Qed.
Print Assumptions write.
