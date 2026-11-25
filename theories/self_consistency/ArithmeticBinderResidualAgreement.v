(** A substituted normal lambda and its product classifier have the same
    weakened argument and the same reduced domain throughout the two
    original greedy histories. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax ArithmeticProductResidualHistories
 ArithmeticParallelHistoryLockstep ArithmeticShiftFunctionality ArithmeticSubstitutionFunctionality ArithmeticGreedyProductProjection ArithmeticParallelPassNodeView.
Module ArithmeticBinderResidualAgreement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation branch:=ArithmeticProductResidualHistories.Binder.branches.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Definition align G W R p q n k x A t C u z r lift lift0 d e f g a b c h j v w l
 (M:derives G (model W R (Succ W))) (P:derives G (frm p)) (Q:derives G (frm q))
 (H:derives G (branch true W R p n k x A t u r lift d e a b j v))
 (F:derives G (branch false W R q n k x A C z r lift0 f g c h w l)):derives G (And (Eq lift lift0)(And (Eq d f)(Eq a c))).
Proof.
 apply and_intro;[eapply ArithmeticShiftFunctionality.shift_unique;[exact M|eapply and_left;exact H|eapply and_left;exact F]|].
 assert (initial:derives G (Eq d f)) by (eapply ArithmeticSubstitutionFunctionality.substitution_unique;[exact M|eapply and_left;eapply and_right;exact H|eapply and_left;eapply and_right;exact F]).
 apply and_intro;[exact initial|];eapply (ArithmeticParallelHistoryLockstep.ends G p q n d f a c r j w P Q initial);
 [eapply and_left;eapply and_right;do 3 eapply and_right;exact H|eapply and_left;eapply and_right;do 3 eapply and_right;exact F].
Qed.
End ArithmeticBinderResidualAgreement.
Print Assumptions ArithmeticBinderResidualAgreement.align.
