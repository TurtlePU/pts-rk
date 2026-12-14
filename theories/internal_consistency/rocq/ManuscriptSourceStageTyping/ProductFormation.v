(** A physical principal-product pair supplies its four sort sites through
    the classifiers of its original formation children. *)
From Stdlib Require Import List.
From ManuscriptSourceStageTyping Require ComparisonQuery ScopedSorts SortSites ProductPair AllocatedIndices.
From ManuscriptSourceTyping Require FormationSites ProductLift.
From ManuscriptUntaggedEquality Require Sites Midpoint StagePrices.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticTermTowerBounds ArithmeticCallBounds
 ArithmeticPairDeductions ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation U:=TypingProgram.sort.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation row Q O q xs:=(fact O(Succ Q)q xs).
Local Abbreviation child Q O c d C t T:=(row Q O Tree[c;tj d C t T]).
Lemma classifier_bound G Q O c d C t T (tree:derives G(child Q O c d C t T)):derives G(Le T Q).
Proof.
 eapply transitive;[|exact(Payment.within _ _ _ _ _ 1 tree)].
 unfold tj,unary;repeat (eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]);
 apply reflexive.
Qed.
Definition children Q O a cd cf:=And(child Q O cd(a 0)(a 1)(a 4)(U(a 6)))
 (child Q O cf(a 3)(binary GExtend(a 1)(a 4))(a 5)(U(a 7))).
Lemma choices G Q O tag W R S H n a cd cf (e:=Midpoint.sites Q tag W R S H)
 (old:derives G(model Q O(Succ Q)))(tables:derives G(Sites.tables e))
 (rw:derives G(Le(it 768 Q)W))(sw:derives G(Le(it 768 Q)S))(nd:derives G(Le n Q))
 (cl:derives G(FormationSites.premises Q O ArithmeticCheckerRules.rule_product a))
 (both:derives G(children Q O a cd cf)):
 derives G(And(ScopedSorts.choice e n(U(a 6)))(ScopedSorts.choice e(Succ n)(U(a 7)))).
Proof.
 pose(nums:=ProductLift.numbers _ _ _ _ cl).
 apply and_intro;eapply SortSites.from_number;try exact old;try exact tables;try exact rw;try exact sw.
 - exact(successor_right _ _ _ nd).
 - exact(classifier_bound _ _ _ _ _ _ _ _(and_left _ _ _ both)).
 - exact(and_left _ _ _ nums).
 - exact(ArithmeticSuccessorDeductions.successor_monotone _ _ _ nd).
 - exact(classifier_bound _ _ _ _ _ _ _ _(and_right _ _ _ both)).
 - exact(and_left _ _ _(and_right _ _ _ nums)).
Qed.
Theorem from_children G Q O tag W R S H z d n a b cd cf cd' cf' A A' B B'
 (e:=Midpoint.sites Q tag W R S H)
 (raw:derives G(model Q O(Succ Q)))(tables:derives G(Sites.tables e))
 (rw:derives G(Le(it 768 Q)W))(sw:derives G(Le(it 768 Q)S))
 (wfit:derives G(Le W z))(rfit:derives G(Le R z))(sfit:derives G(Le S z))
 (depth:derives G(row Q O Natural[d;n]))
 (first:derives G(FormationSites.premises Q O ArithmeticCheckerRules.rule_product a))
 (second:derives G(FormationSites.premises Q O ArithmeticCheckerRules.rule_product b))
 (left:derives G(children Q O a cd cf))(right:derives G(children Q O b cd' cf'))
 (domain:derives G(ComparisonQuery.output e z n(U(a 6))(U(b 6)) A A'))
 (body:derives G(ComparisonQuery.output e z(Succ n)(U(a 7))(U(b 7)) B B')):
 derives G(ComparisonQuery.output e(it StagePrices.storage z)n(U(a 11))(U(b 11))
  (TypingProgram.prod(a 6)(a 7)A B)(TypingProgram.prod(b 6)(b 7)A' B')).
Proof.
 pose(nd:=Payment.within _ _ _ _ _ 1 depth).
 pose(L:=choices _ _ _ _ _ _ _ _ _ _ _ _ raw tables rw sw nd first left).
 pose(M:=choices _ _ _ _ _ _ _ _ _ _ _ _ raw tables rw sw nd second right).
 pose(indices:=AllocatedIndices.both G e z n(a 6)(b 6)(a 7)(b 7)tables wfit sfit
  (and_right _ _ _ domain)(and_right _ _ _ body)(and_left _ _ _ L)(and_left _ _ _ M)
  (and_right _ _ _ L)(and_right _ _ _ M)).
 apply(ProductPair.at_indices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw tables wfit rfit sfit first second).
 - exact(and_left _ _ _ indices).
 - exact(and_right _ _ _ indices).
 - exact(and_left _ _ _ domain).
 - exact(and_left _ _ _ body).
Qed.
Print Assumptions choices.
Print Assumptions from_children.
