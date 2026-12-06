(** Price one context cell against its original context code.  The
    physical source width is fixed throughout a binder traversal. *)
From Stdlib Require Import List Lia.
From ManuscriptCompactPrice Require Budget.
From ManuscriptPricedCuts Require Cut.
From ManuscriptPassCertificateCost Require Double.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticShiftPolynomial
 ArithmeticProductComparison ArithmeticAdditionOrder ArithmeticPairDeductions ArithmeticCallBounds
 ArithmeticPairSquaring ArithmeticTermTowerBounds ArithmeticContextInsertionSyntax.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation Q:=Double.ceiling.
Definition source W:=it 256 W.
Lemma mono G z i j (ord:le G i j):le G(Budget.price z i)(Budget.price z j).
Proof. apply Double.mono,ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.monotone;[apply reflexive|exact ord]. Qed.
Lemma base G z i:le G z(Budget.price z i).
Proof. eapply transitive;[apply Budget.seed|apply mono,zero]. Qed.
Lemma left G D A:le G(Succ D)(ext D A).
Proof. eapply transitive;[apply ArithmeticPairDeductions.left_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. Qed.
Lemma right G D A:le G A(ext D A).
Proof. eapply transitive;apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound. Qed.

Lemma extend G z D A E Y (prev:le G E(Budget.price z D))(ann:le G Y z):
 le G(ext E Y)(Budget.price z(ext D A)).
Proof.
 eapply transitive;[|apply mono,left].
 apply(Budget.next G z D 14);[lia|].
 apply(Budget.pair_layer G z D 7);[eapply transitive;[apply Budget.atom_fits|apply(Budget.layer_le G z D 0 7);lia]|].
 apply(Budget.pair_layer G z D 0);[exact prev|exact(transitive _ _ _ _ ann(base G z D))].
Qed.

Lemma raise G W D A u y V R (raw:derives G(model V R(Succ V)))
 (prev:le G u(Budget.price W D))(row:derives G(fact R(Succ V)Shift[Zero;u;y])):
 le G y(Budget.price W(ext D A)).
Proof.
 eapply transitive;[|apply mono,left].
 apply(Budget.next G W D 1);[lia|].
 eapply transitive;[exact(ArithmeticShiftPolynomial.bound G V R u Zero y raw row)|].
 eapply right_equality;[apply symmetry,Double.next|apply ArithmeticPairSquaring.monotone,prev].
Qed.
Lemma cut G W D A u y k V R (raw:derives G(model V R(Succ V)))
 (src:le G(ext D A)W)(prev:le G u(Budget.price W D))(row:derives G(fact R(Succ V)Substitute[k;u;A;y])):
 le G y(source W).
Proof.
 pose(C:=it 80 W).
 assert(d:le G D W)by(eapply transitive;[apply ArithmeticCallBounds.forget_successor,left|exact src]).
 assert(op:le G u(Q C)).
 { eapply transitive;[exact prev|]. eapply transitive;[exact(Budget.limit G W D d)|].
   eapply transitive;[apply Budget.fixed_height|apply(ArithmeticTermTowerBounds.increasing 2)]. }
 assert(body:le G A(Q C)).
 { eapply transitive;[exact(right G D A)|]. eapply transitive;[exact src|].
   eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 80)|apply(ArithmeticTermTowerBounds.increasing 2)]. }
 eapply transitive;[exact(Cut.accepted G V R k u A y C C raw row op body)|].
 pose(p:=ArithmeticTermTowerBounds.expression_bound(Q(Double.score(Var 0)(Var 0)))G(fun _=>C)C(fun _=>reflexive _ _)).
 eapply transitive;[exact p|];unfold C,source;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Print Assumptions extend.
Print Assumptions cut.
