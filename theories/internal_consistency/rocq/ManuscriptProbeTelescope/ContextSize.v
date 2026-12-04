(** Extending the oldest end of a typing context changes its code under
    every intervening binder. The two resulting telescope codes stay in
    a fixed elementary window over the incoming table. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticCheckerProgram
 ArithmeticRawExponentBudget ArithmeticPairEnvelope ArithmeticFusedFutureInsertionEnvelope ArithmeticAdditionCancellation
 ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticCallBounds ArithmeticExponentLaws.
From ManuscriptArithmeticTyping Require HeadFacts TypingProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation band := ArithmeticFusedFutureInsertionEnvelope.band.
Local Abbreviation budget := ArithmeticFusedFutureInsertionEnvelope.budget.
Definition seed V:=Add V (Add HeadFacts.probe_types HeadFacts.probe_grades).
Definition pair V n D E:=And (band (seed V) n D) (band (seed V) n E).
Definition ceiling V:=Exp (ArithmeticRawExponentBudget.exponent Zero (budget (seed V)) V).
Lemma start G V:derives G (pair V Zero HeadFacts.probe_types HeadFacts.probe_grades).
Proof.
 apply and_intro;apply ArithmeticFusedFutureInsertionEnvelope.enter.
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left].
Qed.
Lemma term_room G V A (small:derives G (Le A V)):
 derives G (ArithmeticPairEnvelope.envelope (budget(seed V)) A).
Proof. unfold ArithmeticPairEnvelope.envelope,budget.
 eapply transitive;[apply ArithmeticAdditionOrder.monotone;[eapply transitive;[exact small|apply ArithmeticAdditionCancellation.extend_right]|apply reflexive]|
 apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower]. Qed.
Lemma lift G V n D E A g (pre:derives G (pair V n D E)) (a:derives G (Le A V)) (r:derives G (Le g V)) :
 derives G (pair V (Succ n) (TypingProgram.extend D A) (TypingProgram.extend E g)).
Proof. apply and_intro;apply ArithmeticFusedFutureInsertionEnvelope.extend;
 first [eapply and_left;exact pre|eapply and_right;exact pre|apply term_room;assumption]. Qed.
Lemma fits G V n X (depth:derives G (Le n V))(H:derives G (band (seed V) n X)):
 derives G (Le X (ceiling V)).
Proof.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 exact (ArithmeticFusedFutureInsertionEnvelope.widen _ _ _ _ _ depth H).
Qed.
Print Assumptions lift.
Print Assumptions fits.
