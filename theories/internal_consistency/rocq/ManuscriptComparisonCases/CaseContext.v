(** The actual incoming slot, shared models and the two measured codes. *)
From Stdlib Require Import List.
From ManuscriptComparisonNodes Require ClauseView NodeView TaggedNode SelectedNode.
From ManuscriptGeneratedComparison Require CommonSlot SetupQuery.
From ManuscriptHeightComparison Require History.
From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptSourceTyping Require FormationSites.
From ManuscriptFormationHeight Require Depth.
From ManuscriptHeightEquality Require Resources.
From ManuscriptUntaggedEquality Require Occurrence OccurrenceRows PriorOccurrence SourceDigit SourceAmbient.
From ManuscriptArithmeticDecoration Require Storage SubjectTags.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticTreeCodes ArithmeticTermTowerBounds ArithmeticWorkerBodyEnvironment
 ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticTypedSourceApplicationRules ArithmeticNaturalFunctionality
 ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticHornProofs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation q:=SetupQuery.query.
Record window G e tags h k z parent := opening {
 models:derives G(Resources.data e);
 raw_room:derives G(Le(it 768(e 0))(e 3));
 six_room:derives G(Le(it 768(e 0))(e 5));
 fits:derives G(Le(CommonSlot.start(q e tags)(Add h k))(e 11));
 digit:derives G(CommonSlot.mark(q e tags)(Add h k)z);
 payment:derives G(Le(it 16384 z)parent);
 history:derives G(ManuscriptHeightComparison.History.prior(q e tags)(e 18)(e 19)(Add h k))
}.
Definition site G e tags p d C s T x l := SelectedNode.view G(e 0)(e 1)(Storage.ceiling(e 0))tags p d C s T x l.
Definition output G e parent n T U x y:=derives G(ComparisonQuery.output(Occurrence.sites e)parent n T U x y).
Lemma baseline G e tags h k z parent (slot:window G e tags h k z parent):derives G(Le(e 17)z).
Proof.
 destruct slot as [F _ _ span selected _ _].
 pose(s:=and_left _ _ _(and_right _ _ _(Resources.fixed _ _ F))).
 assert(order:derives G(Le(Occurrence.position e Zero)(CommonSlot.start(q e tags)(Add h k)))).
 { eapply transitive;[apply SourceDigit.monotone,ArithmeticSuccessorDeductions.successor_monotone,zero|apply ArithmeticAdditionCancellation.extend_right]. }
 exact(ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _(Resources.tower _ _ F)order span s selected).
Qed.
Lemma number G W O k a (v:derives G(FormationSites.premises W O(ClauseView.clause k)a)):
 derives G(fact O(Succ W)Natural[a 0;a 2]).
Proof. destruct k;unfold FormationSites.premises in v;
 cbv beta iota zeta delta [ClauseView.clause ArithmeticCheckerRules.rule_sort ArithmeticCheckerRules.rule_variable
 ArithmeticCheckerRules.rule_product ArithmeticCheckerRules.rule_lambda ArithmeticCheckerRules.rule_application
 ArithmeticCheckerRules.rule_conversion ArithmeticHornProofs.premises make map ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas] in v;
 rewrite ArithmeticCallSyntax.invoke_subst,ArithmeticHornInstanceSyntax.predicate_inst in v;
 exact(and_left _ _ _ v).
Qed.
Section One.
Variables (G:list formula)(e:nat->term)(tags p d C s T x l:term)(k:SubjectTags.source_rule)(a b:nat->term).
Variable V: site G e tags p d C s T x l k a b.
Definition fields : (derives G(Eq(a 0)d)* (derives G(Eq(a 1)C)*
 (derives G(Eq(SelectedNode.subject k a)s)*derives G(Eq(SelectedNode.classifier k a)T))))%type.
Proof.
 pose proof(SelectedNode.original_judgment _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V)as E.
 rewrite SelectedNode.judgment in E;exact(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ E).
Defined.
Lemma depth n (m:derives G(model(e 0)(e 1)(Succ(e 0))))(N:derives G(fact(e 1)(Succ(e 0))Natural[d;n])):
 derives G(Eq(a 2)n).
Proof.
 pose(P:=number _ _ _ _ _ (SelectedNode.premises _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V)).
 exact(ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ m
   (two_equal _ _ _ _ _ _ _ _ (fst fields)(eq_reflexivity _ _)P)N).
Qed.
Lemma height h (H:derives G(Depth.tree(e 18)(e 19)p h)):
 derives G(Depth.tree(e 18)(e 19)(NodeView.node k a(codes(TaggedNode.proofs k b)))h).
Proof. eapply two_equal;[apply symmetry;exact(SelectedNode.raw_root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V)|apply eq_reflexivity|exact H]. Qed.
End One.
Lemma retarget G e v parent n n' T T' U U' x x' y y'
 (within:derives G(Le v parent))(N:derives G(Eq n n'))(A:derives G(Eq T T'))(B:derives G(Eq U U'))
 (X:derives G(Eq x x'))(Y:derives G(Eq y y'))(P:output G e v n T U x y):output G e parent n' T' U' x' y'.
Proof.
 apply and_intro.
 - exact(ArithmeticEquality.transitivity _ _ _ _ (symmetry _ _ _ X)(ArithmeticEquality.transitivity _ _ _ _ (and_left _ _ _ P)Y)).
 - apply(PriorOccurrence.widen _ _ v);[exact(OccurrenceRows.endpoints G e v n T U n' T' U' N A B(and_right _ _ _ P))|exact within].
Qed.
Print Assumptions baseline.
Print Assumptions depth.
Print Assumptions height.
