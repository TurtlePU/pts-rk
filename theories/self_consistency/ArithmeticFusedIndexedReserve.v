(** A remembered row pays the unit binder directly from its standing
    window.  Successor depth and residual reach spend the same unit. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticOrderDifference
 ArithmeticFusedFutureGuardedEntries ArithmeticFusedTerminalProductLift ArithmeticTypingRowDescent.
Module ArithmeticFusedIndexedReserve.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition start G N e:derives G (Le (Add N e) (Add Zero (Add (Succ N) e))).
Proof. eapply right_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|].
 apply ArithmeticAdditionOrder.left_monotone,successor_right,reflexive. Defined.
Definition available G N d e h (depth:derives G (Le (Succ d) N))
 (reserve:derives G (Le (Add N e) (Add d h))):derives G (Le (Succ e) h).
Proof.
 eapply (ArithmeticFusedFutureGuardedEntries.cancel _ d);eapply left_equality;[apply symmetry,arithmetic,addition_successor|].
 eapply left_equality;[apply ArithmeticSuccessorDeductions.left_successor|].
 eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,depth|exact reserve].
Defined.
Definition peel G N d e h (depth:derives G (Le (Succ d) N))
 (reserve:derives G (Le (Add N e) (Add d h))):
 derives G (ArithmeticOrderDifference.difference (Succ Zero) h).
Proof. apply ArithmeticOrderDifference.total;eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|
 exact (available _ _ _ _ _ depth reserve)]. Defined.
Definition remainder G N d e h y (reserve:derives G (Le (Add N e) (Add d h)))
 (remaining:derives G (Eq h (Add (Succ Zero) y))):derives G (Le (Add N e) (Add (Succ d) y)).
Proof.
 eapply right_equality;[|exact reserve].
 eapply ArithmeticEquality.transitivity;[apply addition_right;exact remaining|].
 eapply ArithmeticEquality.transitivity;[apply addition_right,ArithmeticFusedTerminalProductLift.successor_cost|].
 eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply symmetry,ArithmeticSuccessorDeductions.left_successor].
Defined.
End ArithmeticFusedIndexedReserve.
Print Assumptions ArithmeticFusedIndexedReserve.peel.
Print Assumptions ArithmeticFusedIndexedReserve.remainder.
