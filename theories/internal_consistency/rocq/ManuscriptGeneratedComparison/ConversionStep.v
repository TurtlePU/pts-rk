(** Peel a conversion on either side of a comparison. Both physical
    children are consumed in the same source checker and height graph. *)
From Stdlib Require Import List.
From ManuscriptGeneratedComparison Require SetupQuery PhysicalRead CommonSlot EqualityCredit Conversion.
From ManuscriptHeightComparison Require History.
From ManuscriptSourceStageTyping Require ComparisonQuery ComparisonRows ConversionPair.
From ManuscriptSourceTyping Require FormationSites.
From ManuscriptHeightEquality Require Resources.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptUntaggedEquality Require Occurrence PriorOccurrence SourceDigit SmallReceiver StagePrices.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticTreeCodes ArithmeticSourcePremiseInduction
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSuccessorDeductions ArithmeticWorkerBodyEnvironment ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Definition key (a:nat->term) := pair_term(nc 7)(codes[a 0;a 1;a 4;a 5;a 6;a 7]).
Definition code (a:nat->term) p v :=
 pair_term(tj(a 0)(a 1)(a 4)(a 6))(pair_term(key a)(codes[p;v])).
Definition side (left:bool)(x y:term) := if left then x else y.
Theorem from_history G left e tags a p v peer h k z parent U x l y b
 (q:=SetupQuery.query e tags)(rank:=Add(side left h k)(side left k h))
 (service:derives G(Resources.data e))
 (slot:derives G(Le(CommonSlot.start q rank)(e 11)))(at_start:derives G(CommonSlot.mark q rank z))
 (pay:derives G(Le(it 16384 z)parent))(ih:derives G(ManuscriptHeightComparison.History.prior q(e 18)(e 19)rank))
 (node:derives G(Depth.tree(e 18)(e 19)(code a p v)h))(other:derives G(Depth.tree(e 18)(e 19)peer k))
 (guards:derives G(FormationSites.premises(e 0)(e 1)ArithmeticCheckerRules.rule_conversion a))
 (typing:derives G(fact(e 1)(Succ(e 0))Tree[p;tj(a 0)(a 1)(a 4)(a 5)]))
 (equality:derives G(ArithmeticSourcePremiseInduction.source e v(ej(a 0)(a 1)(a 5)(a 6)(unary TSort(a 7)))))
 (retained:derives G(fact(e 1)(Succ(e 0))Tree[peer;tj(a 0)(a 1)(a 4)U]))
 (xtag:derives G(SubjectTags.row(Storage.ceiling(e 0))tags p x l))
 (ytag:derives G(SubjectTags.row(Storage.ceiling(e 0))tags peer y b)):
 derives G(ComparisonQuery.output(Occurrence.sites e)parent(a 2)(side left(a 6)U)(side left U(a 6))(side left x y)(side left y x)).
Proof.
 pose(md:=Resources.depth _ _ service). pose(sg:=Resources.tower _ _ service).
 pose(num:=Conversion.number G e a guards).
 pose(typing_height:=PhysicalRead.physical_child G _ _ _ _ [p;v] 0 p h eq_refl md node).
 pose(eq_height:=PhysicalRead.physical_child G _ _ _ _ [p;v] 1 v h eq_refl md node).
 assert(fits:derives G(Le h rank))by(destruct left;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]).
 pose(edge:=EqualityCredit.from_child G e tags v h (a 0)(a 1)(a 5)(a 6)(unary TSort(a 7))(a 2)rank z
    service equality eq_height fits num slot at_start).
 pose(fixed:=Resources.fixed _ _ service). pose(room:=and_right _ _ _(and_right _ _ _ fixed)).
 assert(order:derives G(Le(Occurrence.position e Zero)(CommonSlot.start q rank))).
 { eapply transitive;[apply SourceDigit.monotone,ArithmeticSuccessorDeductions.successor_monotone,zero|].
   apply ArithmeticAdditionCancellation.extend_right. }
 pose(first:=ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _ sg order slot
   (and_left _ _ _(and_right _ _ _ fixed))at_start).
 pose(six:=transitive _ _ _ _ (and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ room))))first).
 pose(fields:=ComparisonRows.registers(side left p peer)(side left peer p)(a 0)(a 1)(a 4)(side left(a 5)U)(side left U(a 5))
  (a 2)(side left x y)(side left l b)(side left y x)(side left b l)z).
 assert(child:derives G(PhysicalRead.output q fields z)).
 { destruct left.
   - apply(PhysicalRead.at_slot G q fields _ _ _ h k z true false eq_refl sg slot at_start ih);
     [exact(and_intro _ _ _ typing(and_intro _ _ _ retained(and_intro _ _ _ num(and_intro _ _ _ xtag ytag))))|exact typing_height|exact other].
   - apply(PhysicalRead.at_slot G q fields _ _ _ k h z false true eq_refl sg slot at_start ih);
     [exact(and_intro _ _ _ retained(and_intro _ _ _ typing(and_intro _ _ _ num(and_intro _ _ _ ytag xtag))))|exact other|exact typing_height]. }
 pose(rows:=and_left _ _ _(and_left _ _ _ fixed)).
 pose(rw:=and_left _ _ _ room). pose(sw:=and_left _ _ _(and_right _ _ _ room)).
 pose(all_paid:=transitive _ _ _ _ (ConversionPair.both_fit G z)pay).
 destruct left.
 - pose(P:=ConversionPair.left G(e 0)(e 1)(e 2)(e 3)(e 4)(e 5)(e 6)z z a(fun _=>x)
    (Resources.original _ _ service)rows rw sw six (reflexive _ _)guards edge y U child).
   apply and_intro;[exact(and_left _ _ _ P)|exact(PriorOccurrence.widen _ _ _ _ _ _ _ (and_right _ _ _ P)all_paid)].
 - pose(P:=ConversionPair.right G(e 0)(e 1)(e 2)(e 3)(e 4)(e 5)(e 6)z z a(fun _=>x)
    (Resources.original _ _ service)rows rw sw six (reflexive _ _)guards edge y U child).
   apply and_intro;[exact(and_left _ _ _ P)|].
   exact(PriorOccurrence.widen _ _ _ _ _ _ _ (and_right _ _ _ P)(transitive _ _ _ _
     (ArithmeticTermTowerBounds.increasing StagePrices.storage G(SmallReceiver.budget z))all_paid)).
Qed.
Print Assumptions from_history.
