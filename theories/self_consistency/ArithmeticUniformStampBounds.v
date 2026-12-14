(** Numerical bounds for the fixed history observers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticRawExponentBudget ArithmeticNumericEnvelopes ArithmeticExponentLaws ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticRankedRedexProgram ArithmeticRankedCompactRows ArithmeticRankedUniformObserver ArithmeticUniformStampObservers.
Module ArithmeticUniformStampBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Theorem grade_room G (p:nat->term):derives G (Le (p 0) (ArithmeticUniformStampObservers.rank_size p)).
Proof.
 pose (B:=p 0);pose (W:=p 1);pose (d:=p 2);pose (v:=ArithmeticRankedUniformObserver.scalar B W d).
 eapply transitive;[|exact (ArithmeticCallBounds.call_field G ArithmeticCheckerProgram.Context (repeat v 6) 0)].
 assert (seed:derives G (Le B (ArithmeticNumericEnvelopes.ambient B))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticNumericEnvelopes.ambient_lower]).
 assert (label:derives G (Le B (ArithmeticRankedUniformObserver.stamps B W))) by (eapply transitive;[exact seed|eapply transitive;[apply ArithmeticRawExponentBudget.input_lower|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower]]).
 apply successor_right;eapply transitive;[exact label|eapply transitive;apply ArithmeticDigitBounds.extend_left].
Qed.
End ArithmeticUniformStampBounds.
Print Assumptions ArithmeticUniformStampBounds.grade_room.
