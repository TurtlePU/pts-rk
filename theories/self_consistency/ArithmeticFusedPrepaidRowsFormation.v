(** Read the two hidden formation rows of the literal application clause
    in its own earlier table. The codomain can be requested one binder
    grade higher with an extra insertion, while the price per row is one. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticMultiplicationOrder
 ArithmeticClauseFormula ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticFusedPrepaidRows ArithmeticFusedPathBudget.
Module ArithmeticFusedPrepaidRowsFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticFusedPrepaidRows.ArithmeticFusedPrepaidRows.
Module N:=ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Local Abbreviation sort:=(ArithmeticCheckerProgram.unary TSort).
Local Abbreviation ext:=(ArithmeticCheckerProgram.binary GExtend).
Local Abbreviation row L P k C t A:=(ArithmeticCheckerFacts.fact L (R.carrier (F.origin P))
 (N.slot N.Typing) [k;C;t;A]).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation two_child P p e g t A:=(spec p (Add one e) (Succ (Add (initial p) g)) t A).

Section Strict.
Context (G:list formula) (P:F.family) (p:parameters) (b j T0 L e g:term)
 (prev:derives G (rows false P p b j)) (st:derives G (R.state (F.origin P) j T0 L))
 (bt:derives G (Le T0 (R.pool_limit (F.origin P)))) (bl:derives G (Le L (R.pool_limit (F.origin P))))
 (paid:derives G (Le (T.reserve e Zero (Succ j)) b)) (grade:derives G (Le (Add g (Succ j)) (R.carrier (F.origin P)))).
Definition child k C t A (h:derives G (row L P k C t A)):derives G (spec p e (Add (initial p) g) t A).
Proof.
 eapply (S.child_within observation G P p Zero b j T0 L e g k C t A);[exact prev|exact st|exact bt|exact bl|exact h| |].
 - eapply transitive;[|exact paid]. unfold T.reserve;apply ArithmeticAdditionOrder.right_monotone,
   ArithmeticMultiplicationOrder.right_monotone,successor_right,reflexive.
 - exact (and_left _ _ _ (S.child_grades G P g j grade)).
Defined.
Definition binder k C t A (h:derives G (row L P k C t A)):derives G (two_child P p e g t A).
Proof.
 eapply change_grade;[apply arithmetic,addition_successor|].
 eapply (S.child observation G P p Zero b j T0 L e one (Succ g) k C t A);
 [exact prev|exact st|exact bt|exact bl|exact h|apply reflexive|exact paid|exact (and_right _ _ _ (S.child_grades G P g j grade))].
Defined.
End Strict.
Section Application.
Context (G:list formula) (P:F.family) (p:parameters) (b j T0 L x e g:term).
Let P':=F.lift 15 P.
Let O:=F.origin P.
Context (prev:derives G (rows false P' p b j))
 (matrix:derives G (ArithmeticRelativeHornActions.matrix N.typing_application (K.syntax_table O) (Succ (K.syntax_bound O)) L (R.carrier O) x))
 (st:derives G (R.state (F.origin P') j T0 (up 15 L)))
 (bt:derives G (Le T0 (R.pool_limit (F.origin P')))) (bl:derives G (Le (up 15 L) (R.pool_limit (F.origin P'))))
 (paid:derives G (Le (T.reserve e Zero (Succ j)) b)) (grade:derives G (Le (Add g (Succ j)) (R.carrier (F.origin P')))).
Definition hidden:derives G (And (spec p e (Add (initial p) g) (Var 4) (sort (Var 9)))
                                 (two_child P' p e g (Var 5) (sort (Var 11)))).
Proof.
 apply and_intro.
 - eapply (child G P' p b j T0 (up 15 L) e g prev st bt bl paid grade (Var 0) (Var 1)).
   exact (ArithmeticRelativeHornArguments.recursive_premise G N.typing_application (K.syntax_table O) (Succ (K.syntax_bound O))
    L (R.carrier O) x 3 (N.slot N.Typing) [Var 0;Var 1;Var 4;sort (Var 9)] ltac:(cbn;lia) eq_refl matrix).
 - eapply (binder G P' p b j T0 (up 15 L) e g prev st bt bl paid grade (Succ (Var 0)) (ext (Var 1) (Var 4))).
   exact (ArithmeticRelativeHornArguments.recursive_premise G N.typing_application (K.syntax_table O) (Succ (K.syntax_bound O))
    L (R.carrier O) x 4 (N.slot N.Typing) [Succ (Var 0);ext (Var 1) (Var 4);Var 5;sort (Var 11)] ltac:(cbn;lia) eq_refl matrix).
Defined.
End Application.
End ArithmeticFusedPrepaidRowsFormation.
Print Assumptions ArithmeticFusedPrepaidRowsFormation.hidden.
