(** Principal abstractions compare the two physical domain and body typings.
    Equality of the written subjects identifies the domain even when the two
    selected body classifiers differ. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptUntaggedEquality Require Occurrence OccurrenceRows ProductSites StagePrices ProductStep ReflexiveStep PriorOccurrence.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation pay:=(it StagePrices.storage).
Local Abbreviation U:=TypingProgram.sort.
Theorem from_children G env z n a b A A' t t'
 (e:=Occurrence.sites env)
 (sites:derives G(ProductSites.ready e))(rw:derives G(Le(e 2)z))
 (rc:derives G(Le(e 3)z))(sw:derives G(Le(e 4)z))
 (subject:derives G(Eq(TypingProgram.lam(a 4)(a 6))(TypingProgram.lam(b 4)(b 6))))
 (domain:derives G(ComparisonQuery.output e z n(U(a 7))(U(b 7))A A'))
 (body:derives G(ComparisonQuery.output e z(Succ n)(a 5)(b 5)t t')):
 derives G(ComparisonQuery.output e(pay(pay z))n(binary TPi(a 4)(a 5))(binary TPi(b 4)(b 5))
 (TypingProgram.lam A t)(TypingProgram.lam A' t')).
Proof.
 pose(same:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ subject).
 pose(refl:=ReflexiveStep.reflexive G e z n(a 4)(and_left _ _ _ sites)rw rc sw).
 pose(dom:=OccurrenceRows.endpoints G env(pay z)n(a 4)(a 4)n(a 4)(b 4)
 (eq_reflexivity _ _)(eq_reflexivity _ _)same refl).
 pose(inc:=ArithmeticTermTowerBounds.increasing StagePrices.storage G z).
 apply and_intro.
 - exact(ArithmeticBinaryConstructors.binary_equal _ _ _ _ _ _(and_left _ _ _ domain)(and_left _ _ _ body)).
 - exact(ProductStep.product G e(pay z)n(a 4)(a 5)(b 4)(b 5)sites(transitive _ _ _ _ rw inc)
   dom(PriorOccurrence.widen _ _ _ _ _ _ _(and_right _ _ _ body)inc)).
Qed.
Lemma fits G z:derives G(Le(pay(pay z))(it 16384 z)).
Proof. rewrite <- ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. Qed.
Print Assumptions from_children.
Print Assumptions fits.
