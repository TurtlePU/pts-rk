(** Four signed projections from the actual product erasures and any signed
    equality between them. The continuation sees the concrete component
    Code, Natural, Shift and Tree rows in one scope. Only models and
    fixed elementary numerical room are supplied. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallSyntax ArithmeticLogicalDeductions ArithmeticTermTowerBounds ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity ArithmeticRawSubstitutionModelSyntax ArithmeticAdditionCancellation.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticEquations Require Import AgreementScope.
From AgreementIntegration Require Import AgreementApplicationResult AgreementApplicationBudget AgreementSelectorPath AgreementChurchSelector AgreementSelectorScope
 AgreementProductView AgreementSymbolicProjection AgreementProductSelectors AgreementErasedScope AgreementSelectorTails.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sel:=AgreementChurchSelector.selector.
From AgreementIntegration Require Import AgreementProjectedRows AgreementRebase.
From ManuscriptUntaggedEquality Require Sites.
From ManuscriptProjectionCost Require ProductSelector SelectorKey Graft Prices Join.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition registers (v:nat->term):=SelectorKey.regs (v 7)(v 8)(v 11)(v 12)(v 9)(lam dummy(v 10)).
Definition fits G z v:=forall i,derives G(Le(registers v i)z).
Lemma view_fits G p n a b A B L v z (P:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n a b A B L v)
 (room:derives G(Le(p 2)z)):fits G z v.
Proof.
 pose(F:=fun o xs i(h:derives G(fact(p 3)(Succ(p 2))o xs))=>transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ i h)) room).
 intros [|[|[|[|[|[|i]]]]]];first[exact(F _ _ 0(domain_high _ _ _ _ _ _ _ _ _ _ _ _ P))|
 exact(F _ _ 0(codomain_high _ _ _ _ _ _ _ _ _ _ _ _ P))|exact(F _ _ 2(shifted_domain _ _ _ _ _ _ _ _ _ _ _ _ P))|
 exact(F _ _ 2(shifted_codomain _ _ _ _ _ _ _ _ _ _ _ _ P))|exact(F _ _ 1(shifted_domain _ _ _ _ _ _ _ _ _ _ _ _ P))|
 exact(F _ _ 1(shifted_codomain _ _ _ _ _ _ _ _ _ _ _ _ P))|destruct i;apply zero].
Qed.
Definition physical f (v:nat->term):=SelectorKey.key f(v 7)(v 8)(v 11)(v 12)(v 9)(lam dummy(v 10)).
Definition evaluate G p n a b A B L v f (h:supply G p)(view:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n a b A B L v):
 derives G(row(p 9)(p 10)n(physical f v)(ap(church v)(sel f))(selected_value v f)).
Proof.
 pose(paid:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 G _ _ (ArithmeticAdditionCancellation.extend_right G (p 0)(p 2))) (allocate _ _ h)).
 pose(sc:=AgreementErasedScope.scope G (p 0)(p 1)(p 2)(p 3)(p 4)(p 5) (source _ _ h)(original _ _ h)(small _ _ h)(include_small _ _ h) paid(digits _ _ h)).
 exact(ProductSelector.evaluated G (p 0)(p 1)(p 2)(p 3)(p 4)(p 5)(p 6)(p 7)(p 9)(p 10)n a b A B L v f view
  (original _ _ h)(small _ _ h)(large _ _ h)(compared _ _ h)(include_small _ _ h)(include_large _ _ h)
  (allocate _ _ h)(digits _ _ h)(substitution _ _ h)(evaluation _ _ h)
  (sc _ _ _ (domain_row _ _ _ _ _ _ _ _ _ _ _ _ view))(sc _ _ _ (codomain_row _ _ _ _ _ _ _ _ _ _ _ _ view))).
Qed.
Definition projected G p n a b c d A B C D L U e v w (h:supply G p)
 (P:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n a b A B L v)(Q:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n c d C D U w)
 (tree:derives G(signed(p 0)(p 1)n e(church v)(church w))) f z
 (vf:fits G z v)(wf:fits G z w)(side:derives G(Le(sel f)z))(price:derives G(Le e z)):
 derives G(Sites.answer(p 11)(p 12)(it 80 z)n(selected_value v f)(selected_value w f)).
Proof.
 pose(W:=transitive _ _ _ _ (include_small _ _ h)(include_large _ _ h)).
 pose(inc:=ArithmeticRelativeModelCarrier.included_models G TypingProgram.program (p 0)(p 0)(p 3)(Succ(p 2))(p 7)(Succ(p 6))(p 1)(p 8)
 (reflexive _ _)(ArithmeticSuccessorDeductions.successor_monotone _ _ _ W)
 (ArithmeticModelCarrier.original_included _ _ _ _ _ W (original _ _ h)(large _ _ h))(source _ _ h)(lifted _ _ h)).
 assert(mid:derives G(row(p 0)(p 8)n e(church v)(church w))).
 { apply and_intro;[exact(and_left _ _ _ tree)|eapply ArithmeticPositiveMonotonicity.use_included;[exact inc|exact(and_left _ _ _ tree)|exact(and_right _ _ _ tree)]]. }
 assert(sc:derives G(AgreementApplicationResult.scope(p 7)(p 6)n(sel f))).
 { eapply(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (include_large _ _ h)(small _ _ h)(large _ _ h)).
   eapply(AgreementSelectorScope.side_scope G (p 4)(p 5)(Add(p 0)(p 2))n Zero Zero Zero f (small _ _ h));[|exact(allocate _ _ h)|exact(digits _ _ h)].
   intros [|[|[|[|[|i]]]]];try apply zero.
   eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 0 (domain_row _ _ _ _ _ _ _ _ _ _ _ _ P))|apply ArithmeticAdditionCancellation.extend_right]. }
 pose(graft:=Graft.congruence G false _ _ _ _ _ _ _ _ _ _ _ (lifted _ _ h)(compared _ _ h)(large _ _ h)(included _ _ h)
 (original_room _ _ h f)(application_room _ _ h f) mid sc).
 change(derives G(Sites.answer(p 11)(p 12)(it 32(it 48 z))n(selected_value v f)(selected_value w f))).
 apply(Join.priced G _ _ _ _ _ _ n (ap(church v)(sel f))(ap(church w)(sel f)) _ _ _ (compared _ _ h)(final _ _ h)(join_room _ _ h)).
 - apply(Sites.put _ _ _ _ _ _ _ (physical f v));[|exact(evaluate _ _ _ _ _ _ _ _ _ _ h P)].
   eapply transitive;[exact(Prices.selector G f(registers v)z vf)|apply ArithmeticTermTowerBounds.height_monotone;lia].
 - eapply(AgreementApplicationResult.take _ _ _ _ _ _ _ _ _ graft);intros J g k mv fee law.
   rewrite Sites.answer_ren,ArithmeticTermTowerBounds.iterate_rename.
   apply(Sites.put _ _ _ _ _ _ _ k);[|exact law].
   eapply transitive;[exact(bound _ _ _ _ fee)|exact(Prices.graft _ _ _ _ (mv _ side)(mv _ price))].
 - apply(Sites.put _ _ _ _ _ _ _ (physical f w));[|exact(evaluate _ _ _ _ _ _ _ _ _ _ h Q)].
   eapply transitive;[exact(Prices.selector G f(registers w)z wf)|apply ArithmeticTermTowerBounds.height_monotone;lia].
Qed.
Print Assumptions projected.
