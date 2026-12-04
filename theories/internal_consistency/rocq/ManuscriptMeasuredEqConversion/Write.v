From Stdlib Require Import List Lia.
From ManuscriptMeasuredEqConversion Require Rows.
From ManuscriptMeasuredBinder Require Bank Node.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptFormationGraph Require RuleGraph GraftBudget MeasuredRow.
From ManuscriptFormationHeight Require Original Depth DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTermTowerBounds ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Module Rule15 := ManuscriptMeasuredEqConversion.Rows.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R:=(fact R(Succ W)).
Local Abbreviation px:=Workspace.price.

(** The output proof number is public here: its second slot is r even
    when the offered first endpoint was produced in a different checker. *)
Theorem keyed G W R z S H a side k r h s c (Q:=Bank.width z)(V:=px Q)
 (source:derives G(model W R(Succ W)))(old_room:le G W z)
 (raw:derives G(model Q S(Succ Q)))(dim:derives G(Depth.model V H))
 (guard:derives G(RuleGraph.guard W R RuleGraph.conversion_eq a))
 (equation:derives G(row W R Tree[r;Rule15.equation a]))
 (first:derives G(row Q S Tree[k;Rule15.typing side a]))(height:derives G(Depth.tree V H k h))
 (first_room:le G k z)(first_height:le G h s)(second_height:le G r s)
 (parent_height:le G(Succ s)c)(parent_room:le G c z):
 derives G(MeasuredRow.body Q S V H(Rule15.target side a)c(Rule15.key side a k r)(Succ s)).
Proof.
 pose(v:=Rule15.cast side a).
 pose(wq:=transitive _ _ _ _ old_room(Node.low G z)).
 pose(eqrow:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ wq source raw equation).
 pose(eqht:=Original.from_tree G Q S V H r(Rule15.equation a)raw dim(reflexive _ _)eqrow).
 pose(sz:=transitive _ _ _ _ parent_height parent_room).
 pose(wf:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G z)(ArithmeticTermTowerBounds.increasing 256 G(px z))).
 pose(raw_bound:=fun x (bound:le G x z)=>transitive _ _ _ _ bound
   (transitive _ _ _ _ wf(ArithmeticTermTowerBounds.increasing 256 G(Node.field z)))).
 pose(gr:=Carriers.guards _ _ _ _ _ _ v source raw wq(Rule15.guard _ _ _ side _ guard)).
 assert(small:Workspace.small G v(Node.field z))by
   (intro i;exact(transitive _ _ _ _(Rule15.bounded _ _ _ side _ guard i)(transitive _ _ _ _ old_room wf))).
 assert(children:forall i p,nth_error[k;r]i=Some p->derives G(DepthView.below V H p(Succ s))).
 { intros [|[|i]] p at0;try(destruct i;discriminate);injection at0 as <-.
   - exact(DepthView.put _ _ _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ first_height)height).
   - exact(DepthView.put _ _ _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ second_height)eqht). }
 pose(cost:=RuleGraph.construct G(Node.field z)Q S V H RuleGraph.conversion v s[k;r] raw dim small
   (Node.fee G z)(Node.room G z s sz)(reflexive _ _)(transitive _ _ _ _ sz(Node.low G z))
   gr(eq_reflexivity _ _)eq_refl
   (GraftBudget.raw _ _ _ _ (raw_bound _ first_room),(GraftBudget.raw _ _ _ _ (raw_bound _
     (transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 equation)old_room)),tt))
   (first,(eqrow,tt))children).
 exact(and_intro _ _ _ (and_left _ _ _(and_right _ _ _ cost))
    (and_intro _ _ _ (and_right _ _ _(and_right _ _ _ cost))parent_height)).
Qed.
Print Assumptions keyed.
