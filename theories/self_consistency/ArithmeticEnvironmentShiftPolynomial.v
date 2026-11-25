(** The square bound holds for EVERY literal EnvShift, including those
    exposed by the existing iterated-environment adjacency theorem. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticStrongInduction
 ArithmeticPairSquaring ArithmeticShiftPolynomial ArithmeticEnvironmentShiftPolynomialSyntax.
Module ArithmeticEnvironmentShiftPolynomial.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments.ArithmeticClauseAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticEnvironmentShiftPolynomialSyntax.ArithmeticEnvironmentShiftPolynomialSyntax.
Definition empty_step G B W R T E F :
 branch shift_empty G W R (Succ B) T (Succ W) (query EnvShift [E;F]) (Le F (ArithmeticPairSquaring.square E)).
Proof.
 unfold branch,raise;cbn [rename_formula];rewrite ArithmeticPairSquaring.square_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C shift_empty R (Succ B) T (Succ W) (slot EnvShift)
    [atom GEmpty;atom GEmpty] [E;F] 0 eq_refl (here _ _)) as HE;
  pose proof (argument C shift_empty R (Succ B) T (Succ W) (slot EnvShift)
    [atom GEmpty;atom GEmpty] [E;F] 1 eq_refl (here _ _)) as HF end.
 eapply right_equality;[apply multiplication;exact HE|].
 eapply left_equality;[exact HF|apply ArithmeticPairSquaring.lower].
Defined.
Definition extension_step G B W R T E F
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HP:derives G (before (property W T) E)) :
 branch shift_extension G W R (Succ B) T (Succ W) (query EnvShift [E;F]) (Le F (ArithmeticPairSquaring.square E)).
Proof.
 pose proof (push 4 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (push 4 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch,raise;cbn [rename_formula];rewrite ArithmeticPairSquaring.square_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C shift_extension R (Succ B) T (Succ W) (slot EnvShift)
    [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;F] 0 eq_refl (here _ _)) as HE;
  pose proof (argument C shift_extension R (Succ B) T (Succ W) (slot EnvShift)
    [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;F] 1 eq_refl (here _ _)) as HF;
  pose proof (recursive_premise C shift_extension R (Succ B) T (Succ W) (query EnvShift [E;F])
    0 (slot EnvShift) [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HC;
  pose proof (external_premise C shift_extension R (Succ B) T (Succ W) (query EnvShift [E;F])
    0 Shift [Zero;Var 1;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HS;
  assert (IH:derives C (at_code (up 4 W) (up 4 T) (Var 0)))
    by (eapply prior_value;[relax PP|eapply right_equality;[exact HE|apply first_bound]]);
  pose proof (use_at C (up 4 W) (up 4 T) (Var 0) (Var 2) IH HC) as Hparent end.
 eapply right_equality;[apply multiplication;exact HE|].
 eapply left_equality;[exact HF|].
 eapply ArithmeticPairSquaring.binary_bound;[exact Hparent|].
 eapply ArithmeticShiftPolynomial.bound;[relax PR|exact HS].
Defined.
Definition point_step G B W R T E F
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (model W R (Succ B) T (Succ W)))
 (HP:derives G (before (property W T) E))
 (HF:derives G (fact T (Succ W) EnvShift [E;F])) : derives G (Le F (ArithmeticPairSquaring.square E)).
Proof. eapply cases;[|exact HM|exact HF];split;[apply empty_step|split;[apply extension_step;assumption|exact tt]]. Defined.
Definition at_step G B W R T E
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (model W R (Succ B) T (Succ W)))
 (HP:derives G (before (property W T) E)) : derives G (at_code W T E).
Proof.
 pose proof (push 1 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (push 1 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 1 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply point_step;[relax PR|relax PM|relax PP|apply here].
Defined.
Definition all_bounds G B W R T
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (model W R (Succ B) T (Succ W))) : derives G (All (property W T)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PR|relax PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T)) end;apply here.
Defined.
Definition bound G B W R T E F
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (model W R (Succ B) T (Succ W)))
 (HF:derives G (fact T (Succ W) EnvShift [E;F])) : derives G (Le F (ArithmeticPairSquaring.square E)).
Proof.
 pose proof (all_elim G _ E (all_bounds G B W R T MR HM)) as HP;rewrite property_inst in HP.
 exact (use_at G W T E F HP HF).
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 6
 (Imp (ArithmeticCheckerFacts.model (Var 5) (Var 3) (Succ (Var 5)))
 (Imp (model (Var 4) (Var 3) (Succ (Var 5)) (Var 2) (Succ (Var 4)))
 (Imp (fact (Var 2) (Succ (Var 4)) EnvShift [Var 1;Var 0])
 (Le (Var 0) (ArithmeticPairSquaring.square (Var 1)))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 6 apply all_intro;do 3 apply imp_intro;eapply bound;[apply under,under,here|apply under,here|apply here]. Defined.
End ArithmeticEnvironmentShiftPolynomial.
Print Assumptions ArithmeticEnvironmentShiftPolynomial.bound.
Print Assumptions ArithmeticEnvironmentShiftPolynomial.universal.
