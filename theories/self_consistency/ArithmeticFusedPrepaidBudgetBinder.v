(** Physical entry and binder extension for the weighted caller grade.
    A real declaration extends lookup at the next ordinary grade; the
    fixed bound then admits the remaining grades of its reserved interval. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticCheckerProgram
 ArithmeticTypingRowDescent ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureComputedEntry ArithmeticFusedGradedFunding
 ArithmeticFusedGradedLookup ArithmeticFusedGradedFamilyRoot ArithmeticFusedMemoryHorizon
 ArithmeticFusedPrepaidBudget ArithmeticFusedPrepaidBudgetScale.
Module ArithmeticFusedPrepaidBudgetBinder.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module W:=ArithmeticFusedPrepaidBudgetScale.ArithmeticFusedPrepaidBudgetScale.
Local Abbreviation state s g:=(ArithmeticFusedGradedLookup.state (target s) (ArithmeticFusedGradedFunding.seed s) g).
Definition root G O s v w Z (ready:ArithmeticFusedFutureFamilyContext.ready G s v w Z):
 derives G (state s (W.absolute O Zero) (depth v) (context v)).
Proof. eapply ArithmeticFusedPrepaidBudget.promote_to;[apply zero|exact (ArithmeticFusedGradedFamilyRoot.root G s v w Z ready)]. Defined.
Definition next_grade G O g:derives G (Le (Succ (W.absolute O g)) (W.absolute O (Succ g))).
Proof.
 eapply right_equality;[apply ArithmeticEquality.symmetry,W.strict|].
 eapply left_equality with (s:=Add (W.absolute O g) (Succ Zero)).
 - eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply ArithmeticEquality.successor,arithmetic,addition_zero].
 - apply ArithmeticAdditionOrder.right_monotone,ArithmeticSuccessorDeductions.successor_monotone,zero.
Defined.
Definition binder G O s v w Z e g j t rank u V (ready:ArithmeticFusedFutureFamilyContext.ready G s v w Z)
 (chosen:duration s=ArithmeticFusedMemoryHorizon.horizon (origin s) O e)
 (grade:derives G (Le (Add g (Succ j)) (ArithmeticTypingRowDescent.carrier (origin s))))
 (parent:derives G (state s (W.absolute O g) (depth v) (context v)))
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) t (unary TSort rank)))
 (joined:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) t (unary TSort rank) u V)):
 derives G (state s (W.absolute O (Succ g)) (Succ (depth v)) (binary GExtend (context v) u)).
Proof.
 eapply ArithmeticFusedPrepaidBudget.promote_to;[apply next_grade|].
 eapply ArithmeticFusedGradedFamilyRoot.binder;[exact ready|exact parent| |exact typed|exact joined].
 rewrite chosen;eapply transitive;[apply W.funded|apply ArithmeticDigitBounds.extend_left].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact grade].
Defined.
End ArithmeticFusedPrepaidBudgetBinder.
Print Assumptions ArithmeticFusedPrepaidBudgetBinder.root.
Print Assumptions ArithmeticFusedPrepaidBudgetBinder.binder.
