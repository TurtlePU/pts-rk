(** Compare two principal original products at one raw context. The signed
    classifier components of the two recursive comparisons are consumed at
    n and Succ n. The original Natural and Maximum rows determine the named
    classifier numerals, including ties. *)
From Stdlib Require Import List.
From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptSourceTyping Require FormationSites ProductLift.
From ManuscriptUntaggedEquality Require Sites StagePacket StagePrices Midpoint ReflexiveStep Occurrence OccurrenceRows.
From ManuscriptArithmeticTyping Require TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticProductRankFunctionality ArithmeticBinaryConstructors
 ArithmeticCallCongruence ArithmeticTermTowerBounds ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation U:=TypingProgram.sort.
Local Abbreviation row Q O q xs:=(fact O(Succ Q)q xs).
Lemma full G a a' b b' A A' B B'
 (one:derives G(Eq a a'))(two:derives G(Eq b b'))(dom:derives G(Eq A A'))(body:derives G(Eq B B')):
 derives G(Eq(TypingProgram.prod a b A B)(TypingProgram.prod a' b' A' B')).
Proof.
 apply ArithmeticBinaryConstructors.binary_equal;[|exact body].
 apply ArithmeticBinaryConstructors.binary_equal;[|exact dom].
 apply ArithmeticBinaryConstructors.binary_equal;apply ArithmeticCallCongruence.pair_equal;
 first[apply eq_reflexivity|exact one|exact two].
Qed.
Lemma named G Q O a b (raw:derives G(model Q O(Succ Q)))
 (first:derives G(FormationSites.premises Q O ArithmeticCheckerRules.rule_product a))
 (second:derives G(FormationSites.premises Q O ArithmeticCheckerRules.rule_product b))
 (left:derives G(Eq(a 6)(b 6)))(right:derives G(Eq(a 7)(b 7))):
 derives G(Eq(a 11)(b 11)).
Proof.
 pose(A:=ProductLift.numbers _ _ _ _ first). pose(B:=ProductLift.numbers _ _ _ _ second).
 pose(ax:=and_left _ _ _ A). pose(ay:=and_left _ _ _(and_right _ _ _ A)).
 pose(mx:=and_left _ _ _(and_right _ _ _(and_right _ _ _ A))). pose(num:=and_right _ _ _(and_right _ _ _(and_right _ _ _ A))).
 pose(bx:=and_left _ _ _ B). pose(by0:=and_left _ _ _(and_right _ _ _ B)).
 eapply ArithmeticProductRankFunctionality.product_rank_unique;[exact raw|exact ax|exact ay|exact num|exact mx| | | |].
 - exact(two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ left)(eq_reflexivity _ _)bx).
 - exact(two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ right)(eq_reflexivity _ _)by0).
 - exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ B))).
 - exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ B))).
Qed.
Theorem at_indices G Q O tag W R S H z n a b A A' B B'
 (e:=Midpoint.sites Q tag W R S H)
 (raw:derives G(model Q O(Succ Q)))(tables:derives G(Sites.tables e))
 (wfit:derives G(Le W z))(rfit:derives G(Le R z))(sfit:derives G(Le S z))
 (first:derives G(FormationSites.premises Q O ArithmeticCheckerRules.rule_product a))
 (second:derives G(FormationSites.premises Q O ArithmeticCheckerRules.rule_product b))
 (ca:derives G(Eq(a 6)(b 6)))(cb:derives G(Eq(a 7)(b 7)))
 (dom:derives G(Eq A A'))(cod:derives G(Eq B B')):
 derives G(ComparisonQuery.output e(ArithmeticTermTowerBounds.iterate StagePrices.storage z)n(U(a 11))(U(b 11))
  (TypingProgram.prod(a 6)(a 7)A B)(TypingProgram.prod(b 6)(b 7)A' B')).
Proof.
 pose(env:=fun j=>nth j[Q;O;tag;W;R;S;H]Zero).
 assert(same:forall j,e j=Occurrence.sites env j)by reflexivity.
 apply and_intro;[exact(full _ _ _ _ _ _ _ _ _ ca cb dom cod)|].
 pose(classes:=ArithmeticCallCongruence.pair_equal _ _ _ _ _(eq_reflexivity G(atom TSort))(named _ _ _ _ _ raw first second ca cb)).
 pose(refl:=ReflexiveStep.reflexive G e z n(U(a 11))tables wfit rfit sfit).
 erewrite (Occurrence.packet_ext e (Occurrence.sites env)) in refl|-* by exact same.
 eapply OccurrenceRows.endpoints;[apply eq_reflexivity|apply eq_reflexivity|exact classes|exact refl].
Qed.
Print Assumptions named.
Print Assumptions at_indices.
