(** Open the physical dependent application at any deletion cutoff. Both
    recursive calls use the actual shortened telescope and operand. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticEquality ArithmeticDomainSyntax ArithmeticSourceStageSelection.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassCertificateCost Require Double Nested.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptDeletionWalk Require ApplicationData ApplicationChildren.
From ManuscriptRetainedChain Require Reached.
From ManuscriptApplicationEntry Require View Details Credit.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Theorem from_rows G p a w Z (site:Reached.site G p(View.head a)w)(kids:View.kids G p a)(raw:View.raw G p a)
 (use:forall J f,moves G J f->forall t h,
  derives J(ApplicationData.details(act f p)(act f a)(act f w)t)->
  derives J(Eq(rn f(w 15))(Succ h))->
  (forall fn:bool,Reached.site J(act f p)(ApplicationData.child fn(act f a))(View.state fn(act f a)(act f w)t h))->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Details.open_details G p a w _ site kids raw).
 intros J f m t wires.
 pose(parent:=View.parent_move _ _ _ _ _ _ m site).
 assert(bound:derives J(Le(View.head(act f a)0)(Double.ceiling(rn f(w 15))))).
 { exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_left _ _ _(Reached.service parent)))))). }
 eapply(Nested.peel J(rn f(w 15))(atom CApplication)(codes(ApplicationChildren.oldfn(act f a)))_ bound).
 intros I g mv h pred _ _.
 pose(mm:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv).
 pose proof(mv _ wires)as details;rewrite View.details_ren,Details.compose in details.
 change(derives I(Eq(rn g(rn f(w 15)))(Succ h)))in pred;rewrite ArithmeticEquality.rename_term_comp in pred.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use I _ mm (act g t)h details pred).
 intro fn;exact(Credit.child _ _ _ _ _ _ fn(View.parent_move _ _ _ _ _ _ mm site)(View.kids_move _ _ _ _ _ mm kids)details pred).
Qed.
Print Assumptions from_rows.
