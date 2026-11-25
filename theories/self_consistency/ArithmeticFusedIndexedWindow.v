(** A single standing slot window can supply a shorter row query.  The
    query path itself bounds its root, including after a binder shift. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticTypingOffsetParameters
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedEntries ArithmeticFusedInsertionPaths
 ArithmeticFusedGradedPaths ArithmeticFusedPathClosure ArithmeticFusedScopedPaths ArithmeticFusedResidualObservation
 ArithmeticFusedResidualReentry ArithmeticFusedTerminalProductGrades.
Module ArithmeticFusedIndexedWindow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module V:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module I:=ArithmeticFusedInsertionPaths.ArithmeticFusedInsertionPaths.
Definition window G N d e h (depth:derives G (Le d N)) (space:derives G (Le (Add N e) (Add d h))):
 derives G (Le e h).
Proof. eapply (ArithmeticFusedFutureGuardedEntries.cancel _ d);eapply transitive;
 [apply ArithmeticAdditionOrder.left_monotone,depth|exact space]. Defined.

Definition limit G q r m e h (le:derives G (Le e h)):
 derives G (Le (I.limit (W.Parameters q r e m)) (I.limit (W.Parameters q r h m))).
Proof.
 assert (inc:derives G (Le (I.box (W.Parameters q r e m)) (I.box (W.Parameters q r h m))))
 by (apply ArithmeticAdditionOrder.left_monotone,le).
 apply I.node_bound;try exact inc;apply ArithmeticAdditionOrder.monotone;exact inc.
Defined.

Definition rooted G Q seed g x (make:derives G (Imp (Le x (I.limit Q)) (V.validity Q seed g x))):
 derives G (V.validity Q seed g x).
Proof.
 pose proof (push 5 (I.limit Q) G _ make) as f;unfold raise in f;cbn [rename_formula] in f;
 rewrite V.validity_ren,I.limit_ren in f.
 apply introduce,imp_intro.
 match goal with |-derives (?cl::?J) _=>pose proof (here J cl) as path end.
 eapply V.observe;[eapply imp_elim;[apply under;exact f|exact (and_left _ _ _ path)]|exact path].
Defined.

Definition shrink G q r m e h seed g j n D y B (le:derives G (Le e h)) (grade:derives G (Le g j))
 (slot:derives G (V.validity (W.Parameters q r h m) seed j (I.node Zero n D y B))):
 derives G (V.validity (W.Parameters q r e m) seed g (I.node Zero n D y B)).
Proof.
 eapply ArithmeticFusedTerminalProductGrades.validity;[exact grade|].
 apply rooted,imp_intro.
 eapply (ArithmeticFusedResidualReentry.reenter_within _ q r r Zero e h m);[apply reflexive| | |apply under;exact slot].
 - eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply under;exact le].
 - apply ArithmeticFusedPathClosure.identity;eapply transitive;[apply here|apply under,limit,le].
Defined.
End ArithmeticFusedIndexedWindow.
Print Assumptions ArithmeticFusedIndexedWindow.shrink.
