From Stdlib Require Import Lia.

(** Compare only the source key used by the price and the source grade
    used in the destination pair. All output wires stay in the same bank. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptFiringDomain Require Firing.
From ManuscriptRetainedEntry Require Entry.
From ManuscriptRetainedBudget Require Budget.
From ManuscriptRetainedPrice Require Shell.
From ManuscriptRetainedSelection Require Leaf.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptRetainedChain Require Spine Reached.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Lemma prices_at G p x y w d h (price:Step.prices G p x w d h)(code:derives G(Eq(y 0)(x 0))):Step.prices G p y w d h.
Proof.
 destruct price as [cap op key room write];constructor;try assumption.
 exact(left_equality _ _ _ _ (ArithmeticEquality.ArithmeticEquality.symmetry _ _ _ code)key).
Qed.
Lemma grade_at G p x y w d h (eq:derives G(Eq(x 6)(y 6)))(selected:derives G(Step.selected p x w d h)):
 derives G(Step.selected p y w d h).
Proof.
 eapply(Step.read _ _ _ _ _ _ _ selected);intros J f m q pair cost;rewrite Step.selected_ren.
 apply(Step.put _ _ _ _ _ _ q);[|exact cost].
 exact(Firing.grade _ _ _ _ _ _ _ _ _ _ _ _ _ _ (m _ eq)pair).
Qed.
Theorem leaf G p x w d h kind s (site:Reached.site G p x w)(price:Step.prices G p x w d h)
 (shape:derives G(Eq(x 0)(Spine.code 0 kind s))):derives G(Step.selected p x w d h).
Proof.
 pose(cap:=Step.caps price);pose(rem:=and_right _ _ _ cap).
 pose(room:=transitive _ _ _ _ (Budget.cut_room G d h)(transitive _ _ _ _
 (ArithmeticTermTowerBounds.increasing 2 G(Budget.height d h))(Step.workspace price))).
 eapply(ManuscriptRetainedSelection.Leaf.at_reached _ G p x w kind(s 0)d h _
  (Reached.ambient site)(Reached.fixed site)(Reached.old site)(Reached.typing site)
  (and_left _ _ _(Reached.service site))(Reached.zero site)(fun i hi _=>Reached.fits site i ltac:(lia))
  (and_right _ _ _(Reached.service site))shape(and_left _ _ _ cap)(and_left _ _ _ rem)(and_right _ _ _ rem)
  (Step.operand price)(Step.original price)room).
 intros J f m q accepted bound;rewrite Step.selected_ren.
 exact(Step.put _ _ _ _ _ _ q accepted(transitive _ _ _ _ bound(Double.mono _ _ _(Budget.cut_room J(rn f d)(rn f h))))).
Qed.
Print Assumptions grade_at.
Print Assumptions leaf.
