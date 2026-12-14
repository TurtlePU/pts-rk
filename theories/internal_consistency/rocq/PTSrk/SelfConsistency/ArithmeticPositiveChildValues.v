(** Internal value determination for the literal Positive constructors,
    assuming only the already smaller child's bounded functionality. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticCallBounds
  ArithmeticCheckerProgram ArithmeticTreeDeductions ArithmeticFormulaActions ArithmeticInductionSyntax
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticClauseAssignments
  ArithmeticGroundHornSyntax ArithmeticCheckerFacts ArithmeticCheckerInversion ArithmeticHornCases
  ArithmeticPositiveCases ArithmeticNumericFunctionSyntax.
Module ArithmeticPositiveChildValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeDeductions.ArithmeticTreeDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases
  ArithmeticPositiveCases.ArithmeticPositiveCases ArithmeticNumericFunctionSyntax.ArithmeticNumericFunctionSyntax.
Definition digit_not_one G odd T n y
  (H:derives G (matrix (digit_clause odd) T n (invoke Positive [Succ Zero;y]))) : derives G Bot.
Proof. eapply unary_small with (i:=1);[lia|].
  eapply first_argument;exact (digit_head G odd T n (Succ Zero) y H). Defined.
Definition one_not_digit G odd T n a y
  (H:derives G (matrix positive_one T n (invoke Positive [constructor odd a;y]))) : derives G Bot.
Proof. eapply unary_small with (i:=1);[lia|].
  apply symmetry;eapply first_argument;exact (one_head G T n (constructor odd a) y H). Defined.
Definition digits_distinct G odd other T n a y (Hodd:odd<>other)
  (H:derives G (matrix (digit_clause odd) T n (invoke Positive [constructor other a;y]))) : derives G Bot.
Proof.
  pose proof (digit_head G odd T n (constructor other a) y H) as D;rewrite constructor_up in D.
  eapply unary_distinct with (tag:=tag odd) (tag':=tag other);
    [destruct odd,other;first [congruence|discriminate]|eapply first_argument;exact D].
Defined.
Definition one_value G W T n y (HL:derives G (model W T n)) (HF:derives G (fact T n Positive [Succ Zero;y])) :
  derives G (Eq y (Succ Zero)).
Proof.
  eapply checker;[|exact HL|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [positive_one;positive_even;positive_odd] G W T n (invoke Positive [Succ Zero;y]) (Eq y (Succ Zero))).
  split;[|split;[|split;[|exact tt]]].
  - change (derives (matrix positive_one T n (invoke Positive [Succ Zero;y])::G) (raise 0 (Eq y (Succ Zero)))).
    rewrite raise_zero.
    apply symmetry;eapply second_argument;eapply one_head;apply here.
  - unfold branch;apply false_elim;exact (digit_not_one _ false T n y (here _ _)).
  - unfold branch;apply false_elim;exact (digit_not_one _ true T n y (here _ _)).
Defined.
Definition same_digit G odd W T n a b y
  (HU:derives G (unique W T n Positive a)) (HB:derives G (Le b W))
  (HF:derives G (fact T n Positive [a;b])) :
  branch (digit_clause odd) G W T n (invoke Positive [constructor odd a;y]) (Eq y (value odd b)).
Proof.
  unfold branch;rewrite locals.
  change (derives (matrix (digit_clause odd) T n (invoke Positive [constructor odd a;y])::context 2 W G)
    (Eq (up 2 y) (up 2 (value odd b)))).
  rewrite value_up.
  pose proof (push 2 W G _ HU) as Huni;unfold raise in Huni;rewrite unique_rename in Huni.
  pose proof (push 2 W G _ HF) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  pose proof (push 2 W G _ HB) as Hbound.
  match goal with |-derives ?C _ =>
    pose proof (digit_head C odd T n (constructor odd a) y (here _ _)) as HE;
    pose proof (digit_fact C odd T n (invoke Positive [constructor odd a;y]) (here _ _)) as HC
  end.
  rewrite constructor_up in HE.
  match goal with |-derives ?C _ =>assert (HA:derives C (Eq (Var 0) (up 2 a)))
    by (eapply unary_injective;eapply first_argument;exact HE) end.
  match goal with |-derives ?C _ =>assert (Hchild:derives C (fact (up 2 T) (up 2 n) Positive [up 2 a;Var 1]))
    by (eapply two_equal;[exact HA|apply eq_reflexivity|exact HC]) end.
  match goal with |-derives ?C _ =>assert (EQ:derives C (Eq (up 2 b) (Var 1))) end.
  { eapply apply_unique;[apply under;exact Huni|apply under;exact Hbound| |apply under;exact Hfact|exact Hchild].
    apply under,variable_bound;lia. }
  eapply transitivity;[apply symmetry;eapply second_argument;exact HE|].
  apply symmetry,value_equal;exact EQ.
Defined.
Definition constructor_value G odd W T n a b y
  (HL:derives G (model W T n)) (HU:derives G (unique W T n Positive a))
  (HB:derives G (Le b W)) (HF:derives G (fact T n Positive [a;b]))
  (HY:derives G (fact T n Positive [constructor odd a;y])) : derives G (Eq y (value odd b)).
Proof.
  eapply checker;[|exact HL|eapply and_left;exact HY|eapply and_right;exact HY].
  change (branches [positive_one;positive_even;positive_odd] G W T n
    (invoke Positive [constructor odd a;y]) (Eq y (value odd b))).
  split;[|split;[|split;[|exact tt]]].
  - unfold branch;apply false_elim;exact (one_not_digit _ odd T n a y (here _ _)).
  - destruct odd.
    + unfold branch;apply false_elim;exact (digits_distinct _ false true T n a y ltac:(discriminate) (here _ _)).
    + exact (same_digit G false W T n a b y HU HB HF).
  - destruct odd.
    + exact (same_digit G true W T n a b y HU HB HF).
    + unfold branch;apply false_elim;exact (digits_distinct _ true false T n a y ltac:(discriminate) (here _ _)).
Defined.
End ArithmeticPositiveChildValues.
Print Assumptions ArithmeticPositiveChildValues.one_value.
Print Assumptions ArithmeticPositiveChildValues.constructor_value.
