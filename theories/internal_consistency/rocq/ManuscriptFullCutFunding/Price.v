(** The economic height is the cut height, independently of the size of
    the regenerated proof. Both slots belong to the same application. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationDepth Require Recurrence.
From ManuscriptFormationGraph Require CutCodomain RuleGraph.
From ManuscriptFormationOperator Require Application.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptFundedBoard Require Board.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptShiftNodes Require Space.
From ManuscriptWeakPrice Require Splits.
From SourceInduction Require SourceLengths.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticFiniteSetActions
 ArithmeticTowerSyntax ArithmeticBoundedDigits ArithmeticSourceWindowBudget ArithmeticCallBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation cap x:=(ArithmeticFiniteSetActions.capacity(Succ x)).
Definition key:=Application.code.
Definition result_height:=CutCodomain.root_cost.

Lemma at_application G a p q h (family:le G h p):
 le G(result_height q h)(key a p q).
Proof.
 eapply transitive;[apply CutCodomain.fee|].
 exact(Recurrence.two G(RuleGraph.label RuleGraph.application a)(RuleGraph.key RuleGraph.application a)
 [p;q] 1 0 q p q h eq_refl eq_refl(reflexive _ _)family).
Qed.
Theorem at_root G e a p q h (entry:derives G(TraceEntry.entry e))
 (app:derives G(fact(e 21)(Succ(e 20))Tree[key a p q;RuleGraph.label RuleGraph.application a]))
 (occ:derives G(PhysicalOccurrence.occurs(e 20)(e 8)(key a p q)))
 (family:le G h p):le G(result_height q h)(e 8).
Proof.
 pose(root:=and_left _ _ _(and_right _ _ _(and_left _ _ _ entry))).
 eapply transitive;[exact(at_application G a p q h family)|].
 exact(PhysicalOccurrence.below_root _ _ _ _(Payment.within _ _ _ _ _ 0(and_right _ _ _ root))
  (Payment.within _ _ _ _ _ 0 app)occ).
Qed.

(** The observer holds Substitute rows over the source and result tag wires.
    All three least-table codes, including the observer, fit before publication. *)
Definition bill W c:=let Q:=Board.Q W c in
 Add(cap(Board.V W c))(Add(cap(Storage.ceiling W))(Add(cap(Storage.ceiling Q))(cap(Space.width W Q)))).
Definition levels:=ArithmeticTermTowerBounds.height(bill(Var 0)(Var 1)).
Lemma computed:levels<=2442. Proof. vm_compute;lia. Qed.
Lemma priced G W c B (w:le G W B)(k:le G c B):le G(bill W c)(it levels B).
Proof. exact(ArithmeticTermTowerBounds.expression_bound (bill(Var 0)(Var 1))G(fun i=>match i with 0=>W|_=>c end) B
 (ltac:(intros [|i];first[exact w|exact k]))). Qed.
Theorem from_digits G H M b T start lo hi old next W c (tower:derives G(ArithmeticTowerSyntax.segment H M b T))
 (gap:le G(Succ(Succ(Succ lo)))hi)(last:le G(SourceLengths.index 814 start hi)H)
 (before:derives G(ArithmeticBoundedDigits.digitF T b(SourceLengths.index 814 start lo)old))
 (after:derives G(ArithmeticBoundedDigits.digitF T b(SourceLengths.index 814 start hi)next))
 (raw:le G W old)(app:le G c old):le G(bill W c)next.
Proof.
 eapply transitive;[exact(priced _ _ _ _ raw app)|].
 eapply transitive;[exact(ArithmeticTermTowerBounds.height_monotone _ _ computed G old)|].
 exact(ArithmeticSourceWindowBudget.repeated 2442 _ _ _ _ _ _ _ _ _ tower(Splits.blocks 3 _ _ _ _ gap)last before after).
Qed.
Eval vm_compute in levels.
Print Assumptions at_root.
Print Assumptions from_digits.
