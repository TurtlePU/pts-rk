(** Compare both replay boards and a full ensuing graft interval with the
    binder's own ten-block reserve.  The cap is the physical parent key. *)
From Stdlib Require Import Lia.
From ManuscriptMeasuredCut Require Planning.
From ManuscriptFundedBoard Require Board.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition first B c:=Board.Q(Workspace.price B)c.
Definition first_levels:=ArithmeticTermTowerBounds.height(first(Var 0)(Var 1)).
Definition levels:=512+2442+2442+2442.
Lemma blocks:levels<=10*814.
Proof. exact (ltac:(vm_compute;lia)). Qed.
Lemma first_fits:first_levels<=2442.
Proof. vm_compute;lia. Qed.
Theorem funded G z B c d (source:le G B(it 512 z))(height1:le G c z)(height2:le G d z):
 le G (it 2442(Planning.allowance(first B c)d))(it levels z).
Proof.
 pose(lo:=it 512 z);pose(f:=fun i=>match i with 0=>B|_=>c end).
 assert(fit:forall i,le G(f i)lo).
 { intros [|i];[exact source|exact(transitive _ _ _ _ height1(ArithmeticTermTowerBounds.increasing 512 _ _))]. }
 pose(x:=ArithmeticTermTowerBounds.expression_bound(first(Var 0)(Var 1))G f lo fit).
 pose(y:=transitive _ _ _ _ x(ArithmeticTermTowerBounds.height_monotone _ _ first_fits G lo)).
 pose(b:=it 2442 lo).
 pose(h:=transitive _ _ _ _ height2(transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 512 _ _)(ArithmeticTermTowerBounds.increasing 2442 _ _))).
 pose(fee:=Planning.fee G(first B c)d b y h).
 unfold levels. repeat rewrite ArithmeticTermTowerBounds.iterate_add.
 exact(ArithmeticTermTowerBounds.monotone 2442 _ _ _ fee).
Qed.
Print Assumptions funded.
