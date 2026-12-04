From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticCallSyntax ArithmeticModelCarrier.
From ManuscriptFormationGraph Require RuleGraph TaggedReplay.
From ManuscriptFundedBinders Require Shape.
From ManuscriptFundedStructural Require Sort.
From ManuscriptCutOffset Require Mixed.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptShiftNodes Require Edges.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts SubjectTags.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation raw W R:=(ArithmeticCheckerFacts.model W R(Succ W)).
Local Ltac unpack guard:=unfold RuleGraph.guard in guard;cbn [TaggedReplay.instruction RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
 ArithmeticCheckerRules.rule_product ArithmeticCheckerRules.rule_lambda ArithmeticCheckerRules.rule_sort
 make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in guard;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in guard;cbn [map subst_term]in guard.
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pull r].
Lemma numbers G W R Q S op a (src:derives G(raw W R))(dst:derives G(raw Q S))(inc:derives G(Le W Q))
 (guard:derives G(RuleGraph.guard W R(TaggedReplay.instruction op)a)):Edges.numbers G Q S op a.
Proof.
 pose(copy:=fun k xs=>ArithmeticModelCarrier.original_fact G W Q R S k xs inc src dst).
 destruct op;cbn [Edges.numbers];try exact tt;unpack guard;try split;apply copy;pull guard.
Qed.
Lemma product G a w m dm im:Edges.ranks G product_case a(Shape.image_regs Shape.product a w m dm im).
Proof. split;apply eq_reflexivity. Qed.
Lemma lambda G a w m dm im:Edges.ranks G lambda_case a(Shape.image_regs Shape.abstraction a w m dm im).
Proof. split;apply eq_reflexivity. Qed.
Lemma sort G w a m:Edges.ranks G sort_case a(Sort.fresh w a m).
Proof. apply eq_reflexivity. Qed.
Print Assumptions numbers.
Print Assumptions product.
