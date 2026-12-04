(** A single elementary bound for the two changing destination contexts
    of one weakening traversal. Source depth, annotations, grades and the
    initial destination contexts are measured against the same ceiling. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticPairSquaring ArithmeticShiftPolynomial
 ArithmeticFusedFutureInsertionEnvelope ArithmeticAdditionCancellation.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptProbeTelescope Require ContextSize.
From ManuscriptErasureShift Require Import Resources.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation sq:=ArithmeticPairSquaring.square. Local Abbreviation ext:=TypingProgram.extend.
Definition band z:=ContextSize.pair(sq z).
Definition ceiling z:=ContextSize.ceiling(sq z).
Theorem initial G z n D E (d:derives G(Le D z))(e:derives G(Le E z)):derives G(band z n D E).
Proof.
 assert(room:derives G(Le z(ContextSize.seed(sq z)))).
 { eapply transitive;[apply ArithmeticPairSquaring.lower|unfold ContextSize.seed;apply ArithmeticAdditionCancellation.extend_right]. }
 apply and_intro;apply ArithmeticFusedFutureInsertionEnvelope.enter;eapply transitive;[exact d|exact room|exact e|exact room].
Qed.
Theorem lift G W R z n D E k A A' g
 (m:derives G(model W R(Succ W)))(before:derives G(band z n D E))
 (dom:derives G(Le A z))(grade:derives G(Le g z))(edge:derives G(graph W R k A A')):
 derives G(band z (Succ n)(ext D A')(ext E g)).
Proof.
 apply ContextSize.lift;[exact before| |].
 - eapply transitive;[exact(ArithmeticShiftPolynomial.bound _ _ _ _ _ _ m edge)|apply ArithmeticPairSquaring.monotone,dom].
 - eapply transitive;[exact grade|apply ArithmeticPairSquaring.lower].
Qed.
Theorem fields G z n D E (depth:derives G(Le n z))(path:derives G(band z n D E)):
 derives G(And(Le D(ceiling z))(Le E(ceiling z))).
Proof.
 pose(bound:=transitive _ _ _ _ depth(ArithmeticPairSquaring.lower G z)).
 apply and_intro;apply(ContextSize.fits G(sq z)n);first[exact bound|exact(and_left _ _ _ path)|exact(and_right _ _ _ path)].
Qed.
Print Assumptions lift.
Print Assumptions fields.
