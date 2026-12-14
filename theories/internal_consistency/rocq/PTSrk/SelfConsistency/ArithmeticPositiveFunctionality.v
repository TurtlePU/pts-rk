(** Actual EA functionality of Positive in the original finite checker model.
    Course-of-values induction descends on the original constructor code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPairDeductions
  ArithmeticCallBounds ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticClauseFormula ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerFacts
  ArithmeticCheckerInversion ArithmeticHornCases ArithmeticPositiveCases ArithmeticPositiveChildValues ArithmeticNumericFunctionSyntax.
Module ArithmeticPositiveFunctionality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerInversion.ArithmeticCheckerInversion
  ArithmeticHornCases.ArithmeticHornCases ArithmeticPositiveCases.ArithmeticPositiveCases
  ArithmeticPositiveChildValues.ArithmeticPositiveChildValues ArithmeticNumericFunctionSyntax.ArithmeticNumericFunctionSyntax.
Lemma twice t : shift_term (shift_term t)=up 2 t.
Proof. unfold shift_term,up;rewrite rename_term_comp;reflexivity. Qed.
Lemma past_property W T n op : past (property W T n op)=
  before (property (shift_term W) (shift_term T) (shift_term n) op) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition one_step G W T n x y z (HL:derives G (model W T n))
  (HK:derives G (fact T n Positive [x;z])) : branch positive_one G W T n (invoke Positive [x;y]) (Eq y z).
Proof.
  change (derives (matrix positive_one T n (invoke Positive [x;y])::G) (raise 0 (Eq y z))).
  rewrite raise_zero.
  pose proof (one_head _ T n x y (here G _)) as HE.
  match goal with |-derives ?C _ =>assert (HF:derives C (fact T n Positive [Succ Zero;z]))
    by (eapply two_equal;[apply symmetry;eapply first_argument;exact HE|apply eq_reflexivity|apply under;exact HK]) end.
  eapply ArithmeticEquality.transitivity;[apply symmetry;eapply second_argument;exact HE|].
  apply symmetry;eapply one_value;[apply under;exact HL|exact HF].
Defined.
Definition digit_step G odd W T n x y z (HL:derives G (model W T n))
  (HP:derives G (before (property W T n Positive) x)) (HK:derives G (fact T n Positive [x;z])) :
  branch (digit_clause odd) G W T n (invoke Positive [x;y]) (Eq y z).
Proof.
  unfold branch;rewrite locals.
  change (derives (matrix (digit_clause odd) T n (invoke Positive [x;y])::context 2 W G) (Eq (up 2 y) (up 2 z))).
  pose proof (push 2 W G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 2 W G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push 2 W G _ HK) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  match goal with |-derives ?C _ =>
    pose proof (digit_head C odd T n x y (here _ _)) as HE;
    pose proof (digit_fact C odd T n (invoke Positive [x;y]) (here _ _)) as HC
  end.
  match goal with |-derives ?C _ =>assert (HA:derives C (Le (Succ (Var 0)) (up 2 x)))
    by (eapply right_equality;[eapply first_argument;exact HE|apply ArithmeticPairDeductions.right_bound]) end.
  match goal with |-derives ?C _ =>assert (HU:derives C (unique (up 2 W) (up 2 T) (up 2 n) Positive (Var 0)))
    by (eapply prior_value;[apply under;exact Hprior|exact HA]) end.
  match goal with |-derives ?C _ =>assert (HF:derives C
    (fact (up 2 T) (up 2 n) Positive [constructor odd (Var 0);up 2 z]))
    by (eapply two_equal;[apply symmetry;eapply first_argument;exact HE|apply eq_reflexivity|apply under;exact Hfact]) end.
  match goal with |-derives ?C _ =>assert (HZ:derives C (Eq (up 2 z) (value odd (Var 1)))) end.
  { eapply constructor_value;[apply under;exact Hmodel|exact HU| |exact HC|exact HF].
    apply under,variable_bound;lia. }
  eapply ArithmeticEquality.transitivity;[apply symmetry;eapply second_argument;exact HE|apply symmetry;exact HZ].
Defined.
Definition point_step G W T n x y z (HL:derives G (model W T n))
  (HP:derives G (before (property W T n Positive) x))
  (HF:derives G (fact T n Positive [x;y])) (HK:derives G (fact T n Positive [x;z])) : derives G (Eq y z).
Proof.
  eapply checker;[|exact HL|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [positive_one;positive_even;positive_odd] G W T n (invoke Positive [x;y]) (Eq y z)).
  split;[exact (one_step G W T n x y z HL HK)|].
  split;[exact (digit_step G false W T n x y z HL HP HK)|].
  split;[exact (digit_step G true W T n x y z HL HP HK)|exact tt].
Defined.
Definition unique_step G W T n x (HL:derives G (model W T n))
  (HP:derives G (before (property W T n Positive) x)) : derives G (unique W T n Positive x).
Proof.
  pose proof (push 2 W G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 2 W G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  unfold unique;rewrite !twice.
  apply all_intro,imp_intro,all_intro,imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax Hmodel|relax Hprior|apply under,here|apply here].
Defined.
Definition all_unique G W T n (HL:derives G (model W T n)) : derives G (All (property W T n Positive)).
Proof.
  apply course_of_values;[apply unique_bounded|].
  pose proof (renaming _ _ S HL) as Hmodel;rewrite model_rename in Hmodel.
  apply all_intro,imp_intro;apply unique_step;[apply under;exact Hmodel|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T n Positive)) end.
  apply here.
Defined.
Definition positive_unique G W T x y z (HL:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Positive [x;y]))
  (HK:derives G (fact T (Succ W) Positive [x;z])) : derives G (Eq y z).
Proof.
  pose proof (all_elim G _ x (all_unique G W T (Succ W) HL)) as HU;rewrite property_inst in HU.
  eapply apply_unique;[exact HU| | |exact HF|exact HK].
  - apply reflects;exact (field_bound G T (Succ W) Positive [x;y] 1 HF).
  - apply reflects;exact (field_bound G T (Succ W) Positive [x;z] 1 HK).
Defined.
End ArithmeticPositiveFunctionality.
Print Assumptions ArithmeticPositiveFunctionality.all_unique.
Print Assumptions ArithmeticPositiveFunctionality.positive_unique.
