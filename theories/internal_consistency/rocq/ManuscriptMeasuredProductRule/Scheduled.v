(** The last product write uses the remainder of this very rule's 8140
    positions. The height bound is recovered from both physical slots. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredProductRule Require Intake Write.
From ManuscriptChangedBinders Require Funding Window.
From ManuscriptEqualityFamily Require Walk.
From ManuscriptMeasuredRules Require Classifier.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationOperator Require Side.
From SourceInduction Require PacketSchedule.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation op:=RuleGraph.product_eq.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition clock a p q:=Window.window(RuleGraph.key op a)[p;q].
Definition family lo a p q:=Side.saved(Funding.middle lo)(Intake.new_body a)(clock a p q).
Theorem write G W R lo out a p q (raw:derives G(model W R(Succ W)))
 (node:derives G(fact R(Succ W)Tree[Intake.parent a p q;RuleGraph.label op a]))
 (guard:derives G(RuleGraph.guard W R op a))(fund:derives G(Intake.bill W R lo out a p q))
 (body:derives G(family lo a p q)):
 derives G(PacketSchedule.packet Classifier.joint out(Intake.parent a p q)(RuleGraph.label op a)).
Proof.
 eapply(Write.from_family raw node guard fund (Funding.middle lo)(clock a p q));[apply ArithmeticTermTowerBounds.increasing| | | |exact body].
 - eapply transitive;[|exact(and_left _ _ _(and_right _ _ _ fund))].
   unfold Funding.middle;rewrite <-ArithmeticTermTowerBounds.iterate_add.
   apply ArithmeticTermTowerBounds.height_monotone;apply PeanoNat.Nat.leb_le;reflexivity.
 - exact(Window.slot G(RuleGraph.key op a)[p;q]0 p eq_refl).
 - exact(transitive _ _ _ _ (Walk.levels G 1 4(clock a p q)ltac:(lia))
    (Window.wrap G(RuleGraph.label op a)(RuleGraph.key op a)[p;q])).
Qed.
Print Assumptions write.
