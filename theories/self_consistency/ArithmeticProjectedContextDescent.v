(** Transfer the same telescope budget through the actual syntax of paired
    abstractions and their product classifiers, or through a sorted product. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticBinderContextRoom ArithmeticFusedSpineLength.
Module ArithmeticProjectedContextDescent.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation focus:=ArithmeticBinderContextRoom.focus.
Local Abbreviation state:=ArithmeticFusedSpineLength.state.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation small:=ArithmeticCallBounds.forget_successor.
Definition subject G s c u z:derives G (Le s (focus s c u z)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticAdditionCancellation.extend_right]. Qed.
Definition image G s c u z:derives G (Le u (focus s c u z)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Qed.
Definition keep G w root j parent t C E (H:derives G (state w root j parent C E)) (B:derives G (Le t parent)):derives G (state w root j t C E).
Proof. apply and_intro;[eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact B|eapply and_left;exact H]|eapply and_right;exact H]. Qed.
Section Binder.
Variables (G:list formula) (w root j C E A B a b:term) (src dst:StructuralCodes.tag).
Local Abbreviation S0:=(binary src A B).
Local Abbreviation U:=(binary dst a b).
Theorem domain T V (H:derives G (state w root j (focus S0 T U V) C E)):
 derives G (state w root j (focus A Zero a Zero) C E).
Proof. eapply keep;[exact H|apply small,ArithmeticBinderContextRoom.proper;[apply first_bound|apply zero|apply small,first_bound|apply zero]]. Qed.
Theorem under_binder T V K k (H:derives G (state w root j (focus S0 T U V) C E))
 (TK:derives G (Le K T)) (Vk:derives G (Le k V)):
 derives G (state w root (Succ j) (focus B K b k) (extend C A)(extend E a)).
Proof.
 eapply ArithmeticBinderContextRoom.enter;[exact H|apply ArithmeticBinderContextRoom.proper;[apply second_bound|exact TK|apply small,second_bound|exact Vk]| |].
 - eapply transitive;[apply small,first_bound|apply subject].
 - eapply transitive;[apply small,first_bound|apply image].
Qed.
End Binder.
Theorem lambda G w root j C E A B K a b k (H:derives G (state w root j (focus (Lam A B)(Pi A K)(Lam a b)(Pi a k)) C E)):
 derives G (state w root (Succ j) (focus B K b k)(extend C A)(extend E a)).
Proof. eapply under_binder;[exact H|apply small,second_bound|apply small,second_bound]. Qed.
Theorem product G w root j C E A B a b T V (H:derives G (state w root j (focus (Pi A B) T (Pi a b) V) C E)):
 derives G (state w root (Succ j) (focus B Zero b Zero)(extend C A)(extend E a)).
Proof. eapply under_binder;[exact H|apply zero|apply zero]. Qed.
End ArithmeticProjectedContextDescent.
Print Assumptions ArithmeticProjectedContextDescent.domain.
Print Assumptions ArithmeticProjectedContextDescent.lambda.
Print Assumptions ArithmeticProjectedContextDescent.product.
