(** Every original single Shift has output code at most the square of its
    input code. The theorem is an actual bounded EA deduction, uniform in the
    cutoff and finite source model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerInversion ArithmeticHornCases
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBinaryConstructors
 ArithmeticPositiveInjectivity ArithmeticPairSquaring ArithmeticShiftPolynomialSyntax ArithmeticShiftPolynomialSteps.
Module ArithmeticShiftPolynomial.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticShiftPolynomialSyntax.ArithmeticShiftPolynomialSyntax
 ArithmeticShiftPolynomialSteps.ArithmeticShiftPolynomialSteps.
Definition point_step G W T t k u (HM:derives G (model W T (Succ W)))
 (HP:derives G (before (property W T) t))
 (HF:derives G (fact T (Succ W) Shift [k;t;u])) : derives G (result t u).
Proof.
 eapply checker;[|exact HM|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [shift_sort;shift_below;shift_above;clause PiNode;clause LamNode;clause AppNode]
 G W T (Succ W) (invoke Shift [k;t;u]) (result t u)).
 split;[exact (copy_branch G shift_sort W T t k u [Var 0;unary TSort (Var 1);unary TSort (Var 1)] eq_refl eq_refl)|].
 split;[exact (copy_branch G shift_below W T t k u [Var 0;unary TVar (Var 1);unary TVar (Var 1)] eq_refl eq_refl)|].
 split;[exact (above_branch G W T t k u HM)|].
 split;[exact (node_branch G W T PiNode t k u HP)|].
 split;[exact (node_branch G W T LamNode t k u HP)|].
 split;[exact (node_branch G W T AppNode t k u HP)|exact tt].
Defined.
Definition at_step G W T t (HM:derives G (model W T (Succ W)))
 (HP:derives G (before (property W T) t)) : derives G (at_code W T t).
Proof.
 pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold at_code;rewrite !ArithmeticPositiveInjectivity.twice.
 apply all_intro,imp_intro,all_intro,imp_intro,imp_intro.
 eapply point_step;[relax PM|relax PP|apply here].
Defined.
Definition all_bounds G W T (HM:derives G (model W T (Succ W))) : derives G (All (property W T)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM;cbn [rename_term] in PM.
 apply all_intro,imp_intro;apply at_step;[apply under;exact PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T)) end;apply here.
Defined.
Definition bound G W T t k u (HM:derives G (model W T (Succ W)))
 (HF:derives G (fact T (Succ W) Shift [k;t;u])) : derives G (Le u (ArithmeticPairSquaring.square t)).
Proof.
 pose proof (all_elim G _ t (all_bounds G W T HM)) as H;rewrite property_inst in H.
 exact (use_at G W T t k u H HF).
Defined.
Definition universal : derives []
 (All (All (All (All (All (Imp (model (Var 4) (Var 3) (Succ (Var 4)))
 (Imp (fact (Var 3) (Succ (Var 4)) Shift [Var 2;Var 1;Var 0])
 (Le (Var 0) (ArithmeticPairSquaring.square (Var 1)))))))))).
Proof. do 5 apply all_intro;apply imp_intro,imp_intro;eapply bound;[apply under,here|apply here]. Defined.
End ArithmeticShiftPolynomial.
Print Assumptions ArithmeticShiftPolynomial.all_bounds.
Print Assumptions ArithmeticShiftPolynomial.bound.
Print Assumptions ArithmeticShiftPolynomial.universal.
