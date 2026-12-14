(** The original context code strictly grows whenever the destination
    gains a binder. It bounds the number of extensions even across an
    application whose inferred product is larger than its subject.
    Only the destination annotations require a computed size bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticAuxiliaryTypingConstructors ArithmeticFusedSpineLength
 ArithmeticRawExponentBudget ArithmeticEnvironmentCodeBudget ArithmeticBinderContextRoom ArithmeticTermTowerBounds.
Module ArithmeticSourceContextBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation entry:=ArithmeticFusedSpineLength.entry.
Definition state v j C E:=And (Le j C)(entry (it 301 v) v j E).
Theorem start G v C E (E0:derives G (Le E v)):derives G (state v Zero C E).
Proof. apply and_intro;[apply zero|apply ArithmeticRawExponentBudget.input,ArithmeticFusedSpineLength.below;eapply transitive;[exact E0|apply ArithmeticAdditionCancellation.extend_right]]. Qed.
Theorem enter G v j C E A U (S0:derives G (state v j C E)) (U0:derives G (Le U (it 301 v))):
 derives G (state v (Succ j)(extend C A)(extend E U)).
Proof.
 apply and_intro.
 - eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;eapply and_left;exact S0|apply first_bound].
 - eapply ArithmeticEnvironmentCodeBudget.extension;[eapply and_right;exact S0|].
   apply ArithmeticRawExponentBudget.input,ArithmeticFusedSpineLength.below;eapply transitive;[exact U0|].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
Qed.
Theorem original G P v j C E n t T (S0:derives G (state v j C E)) (H:derives G (typing P n C t T)):derives G (Le j (normal_bound P)).
Proof. eapply transitive;[eapply and_left;exact S0|exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Typing [n;C;t;T] 1 H)]. Qed.
Theorem context G v j C E (S0:derives G (state v j C E)) (J:derives G (Le j v)):derives G (Le E (it 343 v)).
Proof.
 pose (w:=it 301 v).
 assert (both:derives G (ArithmeticFusedSpineLength.state w v j Zero E E)).
 { apply and_intro;[eapply left_equality;[apply ArithmeticEquality.symmetry,arithmetic,addition_zero|exact J]|apply and_intro;eapply and_right;exact S0]. }
 eapply transitive;[do 3 eapply and_right;exact (ArithmeticFusedSpineLength.values _ _ _ _ _ _ _ both)|].
 apply (ArithmeticBinderContextRoom.price G w v w);[apply reflexive|apply ArithmeticTermTowerBounds.increasing].
Qed.
End ArithmeticSourceContextBudget.
Print Assumptions ArithmeticSourceContextBudget.enter.
Print Assumptions ArithmeticSourceContextBudget.original.
Print Assumptions ArithmeticSourceContextBudget.context.
