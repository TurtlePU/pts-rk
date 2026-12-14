(** The bounded row retains its own scope guard. Thus a reflexive source
    edge never needs an extra external scoping hypothesis. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionIdentityInduction ArithmeticSuperdevelopmentSubstitutionActionSyntax.
Module ArithmeticSuperdevelopmentSubstitutionIdentityRow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionActionSyntax.ArithmeticSuperdevelopmentSubstitutionActionSyntax.
Local Abbreviation induction:=ArithmeticSuperdevelopmentSubstitutionIdentityInduction.on_scoped.
Local Abbreviation algebra:=ArithmeticSuperdevelopmentSubstitutionIdentityInduction.algebra.
Theorem from_cases G p m t (M:derives G (model (p 4) (p 5) (Succ (p 4)))) (room:derives G (Le (p 13) (p 6))) (F:algebra G claim p):derives G (row p m t t).
Proof.
 apply build;intros K f mv n k x y a b H.
 pose proof (mv _ M) as mm;rewrite model_rename in mm.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))) as S.
 pose proof (ArithmeticSuperdevelopmentSubstitutionIdentityInduction.lift G claim p K f mv F) as cc.
 eapply use;[exact (mv _ room)|exact (induction K claim (ren f p) (rename_term f m) (rename_term f t) mm S cc)|exact H].
Qed.
End ArithmeticSuperdevelopmentSubstitutionIdentityRow.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionIdentityRow.from_cases.
