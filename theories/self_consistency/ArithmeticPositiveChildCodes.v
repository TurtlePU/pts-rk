(** Internal determination of a positive numeral's constructor code from its
    value, using only the smaller child's bounded encoding uniqueness. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticCallBounds ArithmeticCallCongruence
  ArithmeticCheckerProgram ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticGroundHornSyntax ArithmeticCheckerFacts
  ArithmeticCheckerInversion ArithmeticHornCases ArithmeticPositiveCases ArithmeticPositiveLower ArithmeticBinaryValueLaws
  ArithmeticEncodingFunctionSyntax.
Module ArithmeticPositiveChildCodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerInversion.ArithmeticCheckerInversion
  ArithmeticHornCases.ArithmeticHornCases ArithmeticPositiveCases.ArithmeticPositiveCases
  ArithmeticEncodingFunctionSyntax.ArithmeticEncodingFunctionSyntax.
Definition digit_not_one G odd W T n x
  (HL:derives G (model (up 2 W) (up 2 T) (up 2 n)))
  (H:derives G (matrix (digit_clause odd) T n (invoke Positive [x;Succ Zero]))) : derives G Bot.
Proof.
  eapply ArithmeticBinaryValueLaws.digit_not_one.
  - eapply ArithmeticPositiveLower.positive_lower;[exact HL|eapply digit_fact;exact H].
  - eapply second_argument;exact (digit_head G odd T n x (Succ Zero) H).
Defined.
Definition one_not_digit G odd W T n a b x
  (HL:derives G (model W T n)) (HF:derives G (fact T n Positive [a;b]))
  (H:derives G (matrix positive_one T n (invoke Positive [x;value odd b]))) : derives G Bot.
Proof.
  eapply ArithmeticBinaryValueLaws.digit_not_one.
  - eapply ArithmeticPositiveLower.positive_lower;[exact HL|exact HF].
  - apply symmetry;eapply second_argument;exact (one_head G T n x (value odd b) H).
Defined.
Definition digits_distinct G odd other T n b x (Hodd:odd<>other)
  (H:derives G (matrix (digit_clause odd) T n (invoke Positive [x;value other b]))) : derives G Bot.
Proof.
  pose proof (digit_head G odd T n x (value other b) H) as D;rewrite value_up in D.
  eapply ArithmeticBinaryValueLaws.digit_disjoint;[exact Hodd|eapply second_argument;exact D].
Defined.
Definition one_code G W T n x (HL:derives G (model W T n)) (HF:derives G (fact T n Positive [x;Succ Zero])) :
  derives G (Eq x (Succ Zero)).
Proof.
  eapply checker;[|exact HL|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [positive_one;positive_even;positive_odd] G W T n (invoke Positive [x;Succ Zero]) (Eq x (Succ Zero))).
  split;[|split;[|split;[|exact tt]]].
  - change (derives (matrix positive_one T n (invoke Positive [x;Succ Zero])::G) (raise 0 (Eq x (Succ Zero)))).
    rewrite raise_zero;apply symmetry;eapply first_argument;eapply one_head;apply here.
  - pose proof (push 2 W G _ HL) as HM;unfold raise in HM;rewrite model_rename in HM.
    unfold branch;apply false_elim;eapply (digit_not_one _ false W T n x);[apply under;exact HM|apply here].
  - pose proof (push 2 W G _ HL) as HM;unfold raise in HM;rewrite model_rename in HM.
    unfold branch;apply false_elim;eapply (digit_not_one _ true W T n x);[apply under;exact HM|apply here].
Defined.
Definition same_digit G odd W T n a b x
  (HU:derives G (unique W T n Positive a)) (HB:derives G (Le b W))
  (HF:derives G (fact T n Positive [a;b])) :
  branch (digit_clause odd) G W T n (invoke Positive [x;value odd b]) (Eq x (constructor odd a)).
Proof.
  unfold branch;rewrite locals.
  change (derives (matrix (digit_clause odd) T n (invoke Positive [x;value odd b])::context 2 W G)
    (Eq (up 2 x) (up 2 (constructor odd a)))).
  rewrite constructor_up.
  pose proof (push 2 W G _ HU) as Huni;unfold raise in Huni;rewrite unique_rename in Huni.
  pose proof (push 2 W G _ HF) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  pose proof (push 2 W G _ HB) as Hbound.
  match goal with |-derives ?C _ =>
    pose proof (digit_head C odd T n x (value odd b) (here _ _)) as HE;
    pose proof (digit_fact C odd T n (invoke Positive [x;value odd b]) (here _ _)) as HC
  end.
  rewrite value_up in HE.
  match goal with |-derives ?C _ =>assert (HV:derives C (Eq (Var 1) (up 2 b)))
    by (eapply ArithmeticBinaryValueLaws.digit_cancel;eapply second_argument;exact HE) end.
  match goal with |-derives ?C _ =>assert (Hchild:derives C (fact (up 2 T) (up 2 n) Positive [Var 0;up 2 b]))
    by (eapply two_equal;[apply eq_reflexivity|exact HV|exact HC]) end.
  match goal with |-derives ?C _ =>assert (EQ:derives C (Eq (up 2 a) (Var 0))) end.
  { eapply apply_unique;[apply under;exact Huni|apply under;exact Hbound| |apply under;exact Hfact|exact Hchild].
    apply under,variable_bound;lia. }
  eapply transitivity;[apply symmetry;eapply first_argument;exact HE|].
  unfold constructor,unary;apply pair_equal;[apply eq_reflexivity|apply symmetry;exact EQ].
Defined.
Definition constructor_code G odd W T n a b x
  (HL:derives G (model W T n)) (HU:derives G (unique W T n Positive a))
  (HB:derives G (Le b W)) (HF:derives G (fact T n Positive [a;b]))
  (HY:derives G (fact T n Positive [x;value odd b])) : derives G (Eq x (constructor odd a)).
Proof.
  eapply checker;[|exact HL|eapply and_left;exact HY|eapply and_right;exact HY].
  change (branches [positive_one;positive_even;positive_odd] G W T n
    (invoke Positive [x;value odd b]) (Eq x (constructor odd a))).
  split;[|split;[|split;[|exact tt]]].
  - unfold branch;apply false_elim;eapply one_not_digit;[apply under;exact HL|apply under;exact HF|apply here].
  - destruct odd.
    + unfold branch;apply false_elim;exact (digits_distinct _ false true T n b x ltac:(discriminate) (here _ _)).
    + exact (same_digit G false W T n a b x HU HB HF).
  - destruct odd.
    + exact (same_digit G true W T n a b x HU HB HF).
    + unfold branch;apply false_elim;exact (digits_distinct _ true false T n b x ltac:(discriminate) (here _ _)).
Defined.
End ArithmeticPositiveChildCodes.
Print Assumptions ArithmeticPositiveChildCodes.one_code.
Print Assumptions ArithmeticPositiveChildCodes.constructor_code.
