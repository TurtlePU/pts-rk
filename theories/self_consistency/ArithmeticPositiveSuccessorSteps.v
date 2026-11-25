(** Literal original Positive clauses prove the successor-code invariant. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPairDeductions
 ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticClauseFormula ArithmeticClauseAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerFacts
 ArithmeticCheckerInversion ArithmeticHornCases ArithmeticPositiveCases ArithmeticPositiveChildCodes
 ArithmeticEncodingFunctionSyntax ArithmeticPositiveInjectivity ArithmeticCallCongruence
 ArithmeticNumeralDeductions ArithmeticPositiveDigitView ArithmeticPairSquaring
 ArithmeticSuccessorCodeBounds ArithmeticPositiveSuccessorSyntax.
Module ArithmeticPositiveSuccessorSteps.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerInversion.ArithmeticCheckerInversion
 ArithmeticHornCases.ArithmeticHornCases ArithmeticPositiveCases.ArithmeticPositiveCases
 ArithmeticPositiveChildCodes.ArithmeticPositiveChildCodes ArithmeticCallCongruence.ArithmeticCallCongruence
 ArithmeticSuccessorCodeBounds.ArithmeticSuccessorCodeBounds ArithmeticPositiveSuccessorSyntax.ArithmeticPositiveSuccessorSyntax.
Definition at_two G W T b (HM:derives G (model W T (Succ W)))
 (HF:derives G (fact T (Succ W) Positive [b;Succ (Succ Zero)])) : derives G (Eq b two_code).
Proof.
 assert (HD:derives G (fact T (Succ W) Positive [b;value false one])).
 { eapply two_equal;[apply eq_reflexivity| |exact HF].
   apply symmetry;exact (ArithmeticNumeralDeductions.add 1 1 G). }
 pose proof (ArithmeticPositiveDigitView.recover G false W T b one HM (reflexive G one) HD) as HV.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM;cbn [rename_term] in PM.
 unfold ArithmeticPositiveDigitView.view,BEx in HV;eapply ex_elim;[exact HV|].
 unfold shift_formula;cbn [rename_formula].
 eapply ArithmeticEquality.transitivity;[eapply and_left;eapply and_right;apply here|].
 unfold two_code,constructor,unary;apply pair_equal;[apply eq_reflexivity|].
 eapply one_code;[relax PM|eapply and_right;eapply and_right;apply here].
Defined.
Definition odd_value G W T t a n b (HM:derives G (model W T (Succ W)))
 (HP:derives G (before (property W T) t)) (HA:derives G (Le (Succ a) t))
 (HF:derives G (fact T (Succ W) Positive [a;n]))
 (HK:derives G (fact T (Succ W) Positive [b;value false (Succ n)])) :
 derives G (Le b (ArithmeticPairSquaring.square (constructor true a))).
Proof.
 pose proof (ArithmeticPositiveDigitView.recover G false W T b (Succ n) HM (successor_monotone G Zero n (zero G n)) HK) as HV.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM;cbn [rename_term] in PM.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite before_rename,property_rename in PP.
 pose proof (renaming _ _ Datatypes.S HA) as PA;cbn [rename_formula rename_term] in PA.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [map rename_term] in PF.
 assert (HN:derives G (Le n W)) by (apply reflects;exact (field_bound G T (Succ W) Positive [a;n] 1 HF)).
 pose proof (renaming _ _ Datatypes.S HN) as PN;cbn [rename_formula] in PN.
 unfold ArithmeticPositiveDigitView.view,BEx in HV;eapply ex_elim;[exact HV|].
 unfold shift_formula;cbn [rename_formula];rewrite ArithmeticPairSquaring.square_rename,constructor_rename.
 eapply left_equality;[apply symmetry;eapply and_left;eapply and_right;apply here|].
 apply ArithmeticSuccessorCodeBounds.odd.
 eapply prior;[relax PP|relax PA|relax PN|eapply and_left;apply here|relax PF|eapply and_right;eapply and_right;apply here].
Defined.
Definition one_step G W T a n b (HM:derives G (model W T (Succ W)))
 (HK:derives G (fact T (Succ W) Positive [b;Succ n])) :
 branch positive_one G W T (Succ W) (invoke Positive [a;n]) (result a b).
Proof.
 unfold branch;rewrite raise_zero.
 match goal with |-derives ?C _=>pose proof (one_head C T (Succ W) a n (here _ _)) as HE end.
 apply or_left,and_intro.
 - apply symmetry;eapply first_argument;exact HE.
 - eapply at_two;[apply under;exact HM|].
   eapply two_equal;[apply eq_reflexivity|apply successor,symmetry;eapply second_argument;exact HE|apply under;exact HK].
Defined.
Definition even_step G W T a n b (HM:derives G (model W T (Succ W)))
 (HK:derives G (fact T (Succ W) Positive [b;Succ n])) :
 branch positive_even G W T (Succ W) (invoke Positive [a;n]) (result a b).
Proof.
 change (branch (digit_clause false) G W T (Succ W) (invoke Positive [a;n]) (result a b)).
 unfold branch;rewrite locals;unfold raise;rewrite result_rename.
 pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 W G _ HK) as PK;unfold raise in PK;rewrite fact_rename in PK;cbn [map rename_term] in PK.
 match goal with |-derives ?C _=>
 pose proof (digit_head C false T (Succ W) a n (here _ _)) as HE;
 pose proof (digit_fact C false T (Succ W) (invoke Positive [a;n]) (here _ _)) as HF;
 assert (HV:derives C (fact (up 2 T) (Succ (up 2 W)) Positive [up 2 b;value true (Var 1)])) end.
 { eapply two_equal;[apply eq_reflexivity|apply successor,symmetry;eapply second_argument;exact HE|apply under;exact PK]. }
 match goal with |-derives ?C _=>
 pose proof (all_elim C _ (Var 0) (ArithmeticPositiveInjectivity.all_injective C (up 2 W) (up 2 T) (Succ (up 2 W)) (under _ _ _ PM))) as HU end.
 rewrite ArithmeticEncodingFunctionSyntax.property_inst in HU.
 match goal with |-derives ?C _=>assert (HB:derives C (Eq (up 2 b) (constructor true (Var 0)))) end.
 { eapply (constructor_code _ true (up 2 W) (up 2 T) (Succ (up 2 W)) (Var 0) (Var 1) (up 2 b));
   [apply under;exact PM|exact HU|apply under;exact (variable_bound 2 W G 1 ltac:(lia))|exact HF|exact HV]. }
 apply or_right;eapply left_equality;[apply symmetry;exact HB|].
 eapply right_equality;[apply multiplication;eapply first_argument;exact HE|apply ArithmeticSuccessorCodeBounds.even].
Defined.
Definition odd_step G W T a n b (HM:derives G (model W T (Succ W)))
 (HP:derives G (before (property W T) a))
 (HK:derives G (fact T (Succ W) Positive [b;Succ n])) :
 branch positive_odd G W T (Succ W) (invoke Positive [a;n]) (result a b).
Proof.
 change (branch (digit_clause true) G W T (Succ W) (invoke Positive [a;n]) (result a b)).
 unfold branch;rewrite locals;unfold raise;rewrite result_rename.
 pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 W G _ HK) as PK;unfold raise in PK;rewrite fact_rename in PK;cbn [map rename_term] in PK.
 match goal with |-derives ?C _=>
 pose proof (digit_head C true T (Succ W) a n (here _ _)) as HE;
 pose proof (digit_fact C true T (Succ W) (invoke Positive [a;n]) (here _ _)) as HF;
 assert (HV:derives C (fact (up 2 T) (Succ (up 2 W)) Positive [up 2 b;value false (Succ (Var 1))])) end.
 { eapply two_equal;[apply eq_reflexivity| |apply under;exact PK].
   eapply ArithmeticEquality.transitivity;[apply successor,symmetry;eapply second_argument;exact HE|apply symmetry,double_successor]. }
 apply or_right;eapply right_equality;[apply multiplication;eapply first_argument;exact HE|].
 eapply odd_value;[apply under;exact PM|apply under;exact PP| |exact HF|exact HV].
 eapply right_equality;[eapply first_argument;exact HE|apply ArithmeticPairDeductions.right_bound].
Defined.
End ArithmeticPositiveSuccessorSteps.
Print Assumptions ArithmeticPositiveSuccessorSteps.at_two.
Print Assumptions ArithmeticPositiveSuccessorSteps.odd_step.
