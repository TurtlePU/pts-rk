(** Apply tight selection to the exact one-binder child produced by entry.
    The continuation also receives its transported parent reconstruction site. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptDeletionWalk Require Import Invariant Services Abstraction.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptDeletionJoint Require Six.
From ManuscriptReachAbstraction Require Body.
From ManuscriptPricedDeletion Require Leaves.
From ManuscriptRetainedEntry Require Parent View Carry.
From ManuscriptRetainedSelection Require Selection Charges Leaf.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Definition consume G p a w t d h Z:=forall J f,TypingViews.moves G J f->forall q,
 View.data J(act f p)(act f a)(act f w)(act f t)->
 derives J(Parent.child(act f p)(act f a)(act f w)(act f t)q)->
 le J q(Q(Charges.height(rn f d)(rn f h)))->derives J(rename_formula f Z).
Theorem from_view C G p a w t k tail d h Z
 (ambient:derives G(subst_formula p(Six.setup C)))
 (old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))(data:View.data G p a w t)
 (shape:derives G(Eq(a 8)(unary(Leaves.tag k)tail)))(caps:Charges.source G a w d h)
 (room:le G(Charges.height d h)(p 21))(use:consume G p a w t d h Z):derives G Z.
Proof.
 pose(ev:=View.observed data);pose(x:=body_row a);pose(v:=Abstraction.state a w t).
 pose(env:=fst(fst(fst(fst(View.parent data))))).
 destruct(Six.resources _ _ _ ambient)as [[ready widths] extra].
 destruct(Charges.produce G p a w t d h data caps)as [s l c q_lift].
 eapply(Leaf.with_trace G p x v k tail(Charges.active d h)h Z env ready widths old(View.old_child _ _ _ _ _ data)
   (View.request ev)(eq_reflexivity _ _)(View.visible ev)(View.reached ev)shape s l c q_lift(Charges.body_key _ _ _ _ _ caps)room).
 intros J f m S q pair table row fee.
 apply(use J f m q(Carry.site _ _ _ _ _ _ _ m data));[|exact fee].
 unfold Selection.paired,x,v,mapped in pair;repeat rewrite state_ren in pair;repeat rewrite Body.body_ren in pair;exact pair.
Qed.
Print Assumptions from_view.
