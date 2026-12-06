(** Instantiate the lookup and erasure services on the same middle digit
    as the physical field induction. *)
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptCompactPrice Require Budget.
From ManuscriptOperandWeakening Require Install.
From ManuscriptReachBinder Require Inputs.
From ManuscriptReachPrice Require Guard Entry Geometry.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G x y := (derives G (Le x y)).
Local Ltac part h := first [exact h | exact (and_left _ _ _ h) |
 let rest := constr:(and_right _ _ _ h) in part rest].

Lemma price G mid r c w (h : derives G (Guard.state mid r c w)) :
 le G (Guard.price mid r) (it 188 mid).
Proof.
 pose (depth := transitive _ _ _ _ (Guard.visit _ _ _ _ _ h) (ArithmeticTermTowerBounds.increasing 108 G mid)).
 exact (transitive _ _ _ _ (Budget.limit _ _ _ depth) (Budget.fixed_height G (Guard.seed mid))).
Qed.
Theorem from_state G (p x w : env) (frame : derives G (Geometry.frame p))
 (guard : derives G (Entry.at_request p x w)) : Inputs.funding G p w (p 30).
Proof.
 pose (F := Install.at_field _ _ _ (Guard.funds _ _ _ _ _ guard)).
 pose (bound := price _ _ _ _ _ guard).
 constructor; first [part frame | exact (Guard.small _ _ _ _ _ guard) |
   exact (transitive _ _ _ _ (F 0) bound) | exact (transitive _ _ _ _ (F 3) bound)].
Qed.
Print Assumptions from_state.
