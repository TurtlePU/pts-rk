(** Positive descent can invoke the joint pass on precisely the two old
    children supplied by its physical application site. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping RoundBudget.
From ManuscriptPricedFire Require Frame.
From ManuscriptOuterWalk Require Hit Children.
From ManuscriptOuterService Require Round.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Theorem service (make:Round.produce):HitTyping.service(RoundBudget.funding Var).
Proof.
 intros G e a h v F L U N x y cf cu c fund models site.
 rewrite RoundBudget.fund_sub in fund.
 pose(t:=Frame.wires h v F L U N x y cf cu c Zero Zero Zero Zero Zero).
 assert(op:derives G(Children.fn e a t)).
 { exact(make G e(a 0)(a 1)(a 2)(a 9)(a 7)h(HitTyping.product a)(a 13)F L cf models fund
   (HitTyping.operator _ _ _ _ _ _ _ _ _ _ _ _ _ _ site)(HitTyping.operator_pass _ _ _ _ _ _ _ _ _ _ _ _ _ _ site)). }
 assert(arg:derives G(Children.arg e a t)).
 { exact(make G e(a 0)(a 1)(a 2)(a 10)(a 8)v(a 5)(a 11)U N cu models fund
   (HitTyping.operand _ _ _ _ _ _ _ _ _ _ _ _ _ _ site)(HitTyping.operand_pass _ _ _ _ _ _ _ _ _ _ _ _ _ _ site)). }
 exact(and_right _ _ _(Hit.from_children G e a t models fund site op arg)).
Qed.
Print Assumptions service.
