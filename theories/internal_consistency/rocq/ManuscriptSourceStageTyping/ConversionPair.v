(** Two conversion eliminations for comparison by the sum of the physical
    codes. The equality child always points from the old classifier to the
    new one. Only the left peel reverses that edge. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptSourceTyping Require FormationSites.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptUntaggedEquality Require StagePacket PriorOccurrence SmallReceiver StructuralSteps Midpoint MiddleStep Sites StagePrices.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornProofs ArithmeticClauseInvariant ArithmeticHornInstanceSyntax
 ArithmeticCallSyntax ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation pay:=SmallReceiver.budget.
Lemma middle_scope G Q O r (actual:derives G(FormationSites.premises Q O rule_conversion r)):
 derives G(fact O(Succ Q) Scope[r 2;r 5]).
Proof. unfold FormationSites.premises in actual;cbn [rule_conversion ArithmeticHornProofs.premises make map ArithmeticClauseInvariant.values] in actual;
 cbv beta iota zeta delta [ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas map] in actual;
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst in actual.
 exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ actual)))).
Qed.
Section Peel.
Variables (G:list formula) (Q O Tag W R S H z earlier:term)(r a:nat->term).
Let e:=Midpoint.sites Q Tag W R S H.
Context (old:derives G(model Q O(Succ Q)))(sites:derives G(Sites.tables e))
 (rw:derives G(Le(Midpoint.fee Q) W))(sw:derives G(Le(Midpoint.fee Q)S))
 (wide:derives G(Le S z))(below:derives G(Le earlier z))
 (guards:derives G(FormationSites.premises Q O rule_conversion r))
 (edge:derives G(StagePacket.packet e earlier(r 2)(r 5)(r 6))).
Theorem right x T (ih:derives G(ComparisonQuery.output e z(r 2)T(r 5)x(a 9))):
 derives G(ComparisonQuery.output e(pay z)(r 2)T(r 6)x(SubjectTags.data SubjectTags.conversion_case a)).
Proof.
 apply and_intro;[exact(and_left _ _ _ ih)|].
 exact(MiddleStep.transitivity _ _ _ _ _ _ _ _ _ _ _ _ _ old sites rw sw wide(middle_scope _ _ _ _ guards)
  (and_right _ _ _ ih)(PriorOccurrence.widen _ _ _ _ _ _ _ edge below)).
Qed.
Theorem left y U (ih:derives G(ComparisonQuery.output e z(r 2)(r 5)U(a 9)y)):
 derives G(ComparisonQuery.output e(pay(pay z))(r 2)(r 6)U(SubjectTags.data SubjectTags.conversion_case a)y).
Proof.
 pose(step:=PriorOccurrence.widen _ _ _ _ _ _ _ edge below).
 pose(back:=StructuralSteps.reverse _ _ _ _ _ _ wide step).
 pose(inc:=ArithmeticTermTowerBounds.increasing StagePrices.storage G z).
 apply and_intro;[exact(and_left _ _ _ ih)|].
 exact(MiddleStep.transitivity _ _ _ _ _ _ _ _ _ _ _ _ _ old sites rw sw (transitive _ _ _ _ wide inc)
 (middle_scope _ _ _ _ guards)back(PriorOccurrence.widen _ _ _ _ _ _ _ (and_right _ _ _ ih)inc)).
Qed.
End Peel.
Theorem both_fit G z:derives G(Le(pay(pay z))(ArithmeticTermTowerBounds.iterate 16384 z)).
Proof. unfold SmallReceiver.budget;rewrite <-ArithmeticTermTowerBounds.iterate_add;
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. Qed.
Print Assumptions right.
Print Assumptions left.
Print Assumptions both_fit.
