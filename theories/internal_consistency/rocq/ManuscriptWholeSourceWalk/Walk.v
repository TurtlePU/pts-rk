From Stdlib Require Import Lia.
(** Evaluate all original rules on one source tree. The variable branch
    sees its physical occurrence in the same tower as the other fifteen. *)
From SourceInduction Require Import Assembler.
Require ManuscriptWholeSourceWalk.Variable.
From ManuscriptFormationOperator Require Driver.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptMeasuredRules Require Generic Propagation Stronger Classifier.
From ManuscriptSourceTypingCases Require Universes Abstraction.
From ManuscriptMeasuredBeta Require Classified.
From ManuscriptMeasuredEqConversion Require Endpoint.
From ManuscriptNestedFamily Require Endpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
From ManuscriptBinderBudget Require Funding Wide.
Local Abbreviation rich:=Classifier.joint.
Section Rules.
Variable product_equality:Wide.at_rule rich RuleGraph.product_eq.
Variable lambda_equality:Wide.at_rule rich RuleGraph.lambda_eq.

Theorem cases:rule_cases_with_prior(template 814 rich)ambient.
Proof.
 unfold rule_cases_with_prior;cbn [ArithmeticCheckerRules.rules all_layouts cases_with_prior].
 Local Ltac solve_rule k build:=apply(Driver.dispatch rich (RuleGraph.cl k)(RuleGraph.shape k) _ _ eq_refl (Generic.builder rich k build)).
 split;[solve_rule RuleGraph.empty Propagation.empty|].
 split;[solve_rule RuleGraph.extend Propagation.extend|].
 split;[solve_rule RuleGraph.sort Universes.sort|].
 split;[exact ManuscriptWholeSourceWalk.Variable.dispatch|].
 split;[solve_rule RuleGraph.product Universes.product|].
 split;[solve_rule RuleGraph.abstraction Abstraction.abstraction|].
 split;[solve_rule RuleGraph.application Propagation.application|].
 split;[solve_rule RuleGraph.conversion Propagation.conversion|].
 split;[solve_rule RuleGraph.reflexivity_rule Stronger.reflexivity_rule|].
 split;[solve_rule RuleGraph.symmetry Propagation.symmetry_rule|].
 split;[solve_rule RuleGraph.transitivity_rule Propagation.transitivity_rule|].
 split;[solve_rule RuleGraph.beta Classified.at_rule|].
 split;[exact(Funding.dispatch rich (RuleGraph.cl RuleGraph.product_eq)(RuleGraph.shape RuleGraph.product_eq)(nc 12)[Var 0;Var 1;Var 4;Var 5;Var 6;Var 7;Var 8;Var 9] ltac:(cbn;lia) eq_refl (Wide.builder rich _ product_equality))|].
 split;[exact(Funding.dispatch rich (RuleGraph.cl RuleGraph.lambda_eq)(RuleGraph.shape RuleGraph.lambda_eq)(nc 13)[Var 0;Var 1;Var 4;Var 5;Var 6;Var 7;Var 8;Var 9;Var 10] ltac:(cbn;lia) eq_refl (Wide.builder rich _ lambda_equality))|].
 split;[solve_rule RuleGraph.application_eq ManuscriptNestedFamily.Endpoint.at_rule|].
 split;[solve_rule RuleGraph.conversion_eq ManuscriptMeasuredEqConversion.Endpoint.classified|exact tt].
Qed.
Theorem run G e c j p l i out (M:certificate G e)(A:derives G(frame e))(F:derives G(source e c j))
 (B:derives G(binary_row(e 0)(e 1)c p l))(I:derives G(Le(index 814(e 6)l)i))
 (H:derives G(Le i(e 2)))(D:derives G(ArithmeticBoundedDigits.digitF(e 5)(e 4)i out)):
 derives G(packet rich out c j).
Proof.
 eapply(answer 814);[|exact B|exact I|exact H|exact(ManuscriptWholeSourceWalk.Variable.digit_bound G e i out A H D)|exact D].
 rewrite <-template_exact;eapply tree_with_prior;[apply template_bounded,ManuscriptMeasuredRules.Classifier.small|exact cases| |exact M|exact F].
 unfold assumptions,ambient;rewrite frame_sub;exact A.
Qed.
End Rules.
Print Assumptions run.
