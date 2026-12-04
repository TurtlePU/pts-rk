(** Select on a real erase_pi view and keep the physical signed key. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticTermTowerBounds ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticShiftScope
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticPositiveMonotonicity ArithmeticRelativeModelCarrier ArithmeticModelCarrier ArithmeticRawSubstitutionModelSyntax.
From ManuscriptArithmeticEquations Require Import AgreementScope.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptArithmeticPass Require Workspace.
From AgreementIntegration Require Import AgreementProductView AgreementApplicationResult AgreementApplicationBudget AgreementSelectorEvaluation
 AgreementSelectorScope AgreementSelectorPath AgreementSelectorTails AgreementChurchSelector AgreementSymbolicProjection AgreementSelectorBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
From ManuscriptProjectionCost Require ScopedSelector SelectorKey.
From AgreementIntegration Require Import AgreementProductSelectors AgreementProjectedRows.
Section End.
Variables (G:list formula)(U H O T B S W R V K n a b A D L:term)(v:nat->term)(f:field_id).
Context (P:product_view G U T(Succ O)H n a b A D L v)
 (src:derives G(model O T(Succ O)))(small:derives G(model B S(Succ B)))(large:derives G(model W R(Succ W)))
 (out:derives G(TypingProgram.model V R(Succ W)K))(ob:derives G(Le O B))(bw:derives G(Le B W))
 (alloc:derives G(Le(Workspace.price(Add U O))B))(base:derives G(Le(scope_width 5)B))
 (replacement:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target B)W))(space:derives G(Le(tier 11 W)V))
 (dom:derives G(scope S B n(v 9)))(cod:derives G(scope S B(Succ n)(v 10))).
Theorem evaluated:derives G(row V K n(SelectorKey.key f(v 7)(v 8)(v 11)(v 12)(v 9)(lam dummy(v 10)))
 (ap(church v)(AgreementChurchSelector.selector f))(selected_value v f)).
Proof.
 eapply(ScopedSelector.write G B S W R V K (Add U O) n (v 7)(v 8) _ _ (v 11)(v 12)(v 9)(lam dummy(v 10)) f
 small large out bw replacement space ltac:(eapply AgreementProductSelectors.payregs;eassumption) alloc base ltac:(eapply AgreementProductSelectors.numA;eassumption) ltac:(eapply AgreementProductSelectors.numB;eassumption)).
 all:first[eapply AgreementProductSelectors.whole_scope;eassumption|exact dom|eapply AgreementProductSelectors.abs_scope;eassumption|
 eapply(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ bw small large);first[eapply AgreementProductSelectors.sx;eassumption|eapply AgreementProductSelectors.sy;eassumption]].
Qed.
End End.
Print Assumptions evaluated.
