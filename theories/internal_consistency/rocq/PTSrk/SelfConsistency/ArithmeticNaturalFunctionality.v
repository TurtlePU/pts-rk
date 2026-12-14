(** Literal guarded Natural inversion and actual EA functionality. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticCallBounds ArithmeticCallSyntax
  ArithmeticCheckerProgram ArithmeticTreeDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticHornInstanceSyntax ArithmeticGroundHornSyntax ArithmeticCheckerFacts
  ArithmeticCheckerInversion ArithmeticHornCases ArithmeticPositiveCases ArithmeticPositiveFunctionality.
Module ArithmeticNaturalFunctionality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeDeductions.ArithmeticTreeDeductions
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerInversion.ArithmeticCheckerInversion
  ArithmeticHornCases.ArithmeticHornCases ArithmeticPositiveCases.ArithmeticPositiveCases
  ArithmeticPositiveFunctionality.ArithmeticPositiveFunctionality.
Definition positive_zero G W T n y (HL:derives G (model W T n)) (HF:derives G (fact T n Positive [Zero;y])) : derives G Bot.
Proof.
  eapply checker;[|exact HL|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [positive_one;positive_even;positive_odd] G W T n (invoke Positive [Zero;y]) Bot).
  split;[|split;[|split;[|exact tt]]].
  - unfold branch;eapply imp_elim;[apply arithmetic,successor_nonzero|].
    eapply first_argument;eapply one_head;apply here.
  - unfold branch;eapply unary_small with (i:=0);[lia|].
    eapply first_argument;exact (digit_head _ false T n Zero y (here _ _)).
  - unfold branch;eapply unary_small with (i:=0);[lia|].
    eapply first_argument;exact (digit_head _ true T n Zero y (here _ _)).
Defined.
Definition view T n x y:=Or (And (Eq x Zero) (Eq y Zero)) (fact T n Positive [x;y]).
Lemma view_rename T n x y f : rename_formula f (view T n x y)=
  view (rename_term f T) (rename_term f n) (rename_term f x) (rename_term f y).
Proof. unfold view;cbn [rename_formula rename_term];rewrite fact_rename;reflexivity. Qed.
Definition zero_head G T n x y (H:derives G (matrix natural_zero T n (invoke Natural [x;y]))) :
  derives G (Eq (invoke Natural [Zero;Zero]) (invoke Natural [x;y])).
Proof. pose proof (and_left _ _ _ H) as D;change (derives G
  (Eq (invoke Natural [Zero;Zero]) (up 0 (invoke Natural [x;y])))) in D.
  unfold up in D;rewrite term_identity in D;exact D.
Defined.
Definition positive_head G T n x y (H:derives G (matrix natural_positive T n (invoke Natural [x;y]))) :
  derives G (Eq (invoke Natural [Var 0;Var 1]) (invoke Natural [up 2 x;up 2 y])).
Proof. pose proof (and_left _ _ _ H) as D;change (derives G
  (Eq (invoke Natural [Var 0;Var 1]) (up 2 (invoke Natural [x;y])))) in D.
  unfold up in D;rewrite invoke_rename in D;exact D.
Defined.
Definition positive_fact G T n t (H:derives G (matrix natural_positive T n t)) :
  derives G (fact (up 2 T) (up 2 n) Positive [Var 0;Var 1]).
Proof. pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as D;
  change (derives G (inst (invoke Positive [Var 0;Var 1]) (predicate (up 2 T) (up 2 n)))) in D;
  rewrite predicate_inst in D;exact D.
Defined.
Definition natural_view G W T n x y (HL:derives G (model W T n)) (HF:derives G (fact T n Natural [x;y])) :
  derives G (view T n x y).
Proof.
  eapply checker;[|exact HL|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [natural_zero;natural_positive] G W T n (invoke Natural [x;y]) (view T n x y)).
  split;[|split;[|exact tt]].
  - change (derives (matrix natural_zero T n (invoke Natural [x;y])::G) (raise 0 (view T n x y))).
    rewrite raise_zero;apply or_left,and_intro;apply symmetry.
    + eapply first_argument;eapply zero_head;apply here.
    + eapply second_argument;eapply zero_head;apply here.
  - change (derives (matrix natural_positive T n (invoke Natural [x;y])::context 2 W G) (raise 2 (view T n x y))).
    unfold raise;rewrite view_rename;apply or_right.
    match goal with |-derives ?C _=>pose proof (positive_head C T n x y (here _ _)) as HE end.
    eapply two_equal;[eapply first_argument;exact HE|eapply second_argument;exact HE|eapply positive_fact;apply here].
Defined.
Definition natural_unique G W T x y z (HL:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Natural [x;y]))
  (HK:derives G (fact T (Succ W) Natural [x;z])) : derives G (Eq y z).
Proof.
  pose proof (natural_view G W T (Succ W) x y HL HF) as HY.
  pose proof (natural_view G W T (Succ W) x z HL HK) as HZ.
  eapply or_elim;[exact HY| |].
  - match goal with |-derives (?A::?C) _=>pose proof (here C A) as Hzero end.
    eapply or_elim;[relax HZ| |].
    + eapply transitivity;[eapply and_right;relax Hzero|apply symmetry;eapply and_right;apply here].
    + apply false_elim;eapply positive_zero;[relax HL|].
      eapply two_equal;[eapply and_left;relax Hzero|apply eq_reflexivity|apply here].
  - match goal with |-derives (?A::?C) _=>pose proof (here C A) as Hpositive end.
    eapply or_elim;[relax HZ| |].
    + apply false_elim;eapply positive_zero;[relax HL|].
      eapply two_equal;[eapply and_left;apply here|apply eq_reflexivity|relax Hpositive].
    + eapply positive_unique;[relax HL|relax Hpositive|apply here].
Defined.
End ArithmeticNaturalFunctionality.
Print Assumptions ArithmeticNaturalFunctionality.positive_zero.
Print Assumptions ArithmeticNaturalFunctionality.natural_view.
Print Assumptions ArithmeticNaturalFunctionality.natural_unique.
