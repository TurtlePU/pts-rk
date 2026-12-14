(** The actual output charge is copied with its observer witness into the
    shared contextual receiver. Both directions use the same local price. *)
From Stdlib Require Import List Lia.
From ManuscriptCostedContext Require BoundedPair PaidContext Quadratic Scratch.
From ManuscriptObserverWindow Require AcceptedWindow.
From ManuscriptObservationCost Require Import Envelope.
From ObserverExpansion Require Rows WalkCostGraft.
From PTSrk.FiniteObservations Require ArithmeticEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticNumeralExponent ArithmeticProductComparison ArithmeticMultiplicationLaws
 ArithmeticMultiplicationOrder ArithmeticTreeDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation price:=ArithmeticEnvelope.price.
Local Abbreviation rn:=rename_term.

Lemma square G k:derives G(Le(Mul k k)(price k)).
Proof. apply ArithmeticProductComparison.monotone;[apply Quadratic.unscale|apply reflexive]. Qed.
Lemma linear G k (pos:derives G(Le(Succ Zero)k)):derives G(Le(WalkCostGraft.cap k)(price k)).
Proof.
 assert(C:derives G(Le(numeral 6)(Exp ArithmeticEnvelope.three))).
 { eapply right_equality;[apply symmetry, (ArithmeticNumeralExponent.power 3)|apply (ArithmeticTreeDeductions.numeral_order 6 8);lia]. }
 eapply transitive with(t:=Mul k(numeral 6)).
 - eapply right_equality;[apply symmetry,arithmetic,multiplication_successor|].
   eapply right_equality;[apply ArithmeticAdditionOrder.commutative|apply Budget.positive_sum,pos].
 - eapply transitive with(t:=ArithmeticEnvelope.scale k).
   + eapply left_equality;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticProductComparison.left_monotone,C].
   + eapply left_equality;[apply ArithmeticMultiplicationLaws.one_right|apply ArithmeticMultiplicationOrder.right_monotone,pos].
Qed.

Definition funding R m X O Y K z N a E t k:=And(PaidContext.ready R m X O Y K z N)
 (And(Le(Scratch.observer z N)X)(And(Le m z)(And(Le a z)(And(Le E z)(And(Le t z)(Le k N)))))).
Lemma funding_ren R m X O Y K z N a E t k f:rename_formula f(funding R m X O Y K z N a E t k)=
 funding(rn f R)(rn f m)(rn f X)(rn f O)(rn f Y)(rn f K)(rn f z)(rn f N)(rn f a)(rn f E)(rn f t)(rn f k).
Proof. unfold funding;cbn [rename_formula];rewrite PaidContext.ready_ren;reflexivity. Qed.
Lemma fund G R m X O Y K z N a E t k (M:derives G(PaidContext.ready R m X O Y K z N))
 (room:derives G(Le(Scratch.observer z N)X))(fs:Rows.fits G z[m;a;E;t])(cap:derives G(Le k N)):
 derives G(funding R m X O Y K z N a E t k).
Proof. unfold funding;apply and_intro;[exact M|];repeat apply and_intro;first[exact room|exact cap|
 exact(Rows.field_at _ _ _ 0 fs)|exact(Rows.field_at _ _ _ 1 fs)|exact(Rows.field_at _ _ _ 2 fs)|exact(Rows.field_at _ _ _ 3 fs)]. Qed.
Local Ltac take h:=first [exact h|exact(and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in take z].
Lemma copy G R m X O Y K z N V H U J a E t q d p k h
 (M:derives G(funding R m X O Y K z N a E t k))(obs:derives G(ObservationProgram.model V R m H))
 (cm:derives G(CostProgram.model U J))(row:derives G(accepted V H U J true a E t q d p h))
 (rate:derives G(Le h(price k))):derives G(BoundedPair.result X O Y K true a E t q p k).
Proof.
 pose(D:=and_left _ _ _ M). apply BoundedPair.put with(d:=d)(h:=h);[|exact rate].
 eapply(AcceptedWindow.copy _ _ _ _ _ _ _ _ _ _ _ z(price N));
 [exact obs|exact cm|take D|take D|cbn[Rows.fits];repeat split;first[exact tt|take M]|
 eapply transitive;[exact rate|apply Quadratic.monotone;take M]|take M|take D|exact row].
Qed.
Print Assumptions linear.
Print Assumptions square.
Print Assumptions copy.
Lemma rebase G R m X O Y K z N V H U J a E t q p k
 (M:derives G(funding R m X O Y K z N a E t k))(obs:derives G(ObservationProgram.model V R m H))
 (cm:derives G(CostProgram.model U J))(out:derives G(BoundedPair.result V H U J true a E t q p k)):
 derives G(BoundedPair.result X O Y K true a E t q p k).
Proof. eapply BoundedPair.view;[exact out|];intros C f d h move P B;rewrite BoundedPair.result_ren.
 eapply(copy _ (rn f R)(rn f m) _ _ _ _ (rn f z)(rn f N) _ _ _ _ _ _ _ _ d _ _ h);
 [pose proof(move _ M) as r;rewrite funding_ren in r;exact r|
 pose proof(move _ obs) as r;rewrite ArgumentSelection.model_rename in r;exact r|
 pose proof(move _ cm) as r;rewrite CostProgram.model_ren in r;exact r|exact P|exact B].
Qed.
