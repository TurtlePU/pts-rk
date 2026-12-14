(** Joint regularity at original rule 11, on the four slots of the same ticket. *)
From Stdlib Require Import List Lia.
From SourceInduction Require Assembler.
From ManuscriptMeasuredBeta Require Rows Sides.
From ManuscriptMeasuredRules Require Physical Ports.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.

Theorem at_rule : Physical.at_rule RuleGraph.beta.
Proof.
 intros G W R lo out a ps length_ok raw tree guard ticket.
 destruct ps as [|p [|f [|t [|u [|v rest]]]]];try discriminate.
 pose(slots:=[p;f;t;u]).
 pose(child:=fun i (ix:i<4)=>and_left _ _ _
   (Ports.child G W R lo out RuleGraph.beta a slots i eq_refl ix ticket)).
 pose(four:=and_intro _ _ _ (child 0 ltac:(lia))(and_intro _ _ _ (child 1 ltac:(lia))
   (and_intro _ _ _ (child 2 ltac:(lia))(child 3 ltac:(lia))))).
 pose(source:=and_left _ _ _ ticket).
 pose(cap:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 tree)source).
 pose(both:=Sides.saved G W R a p f t u lo out raw guard four source cap (and_left _ _ _(and_right _ _ _ ticket))).
 exact(Joint.equality _ _ _ _ _ _ _ _ (and_left _ _ _ both)(and_right _ _ _ both)).
Qed.

Theorem builder : Assembler.builder 2442 Joint.joint
 (RuleGraph.cl RuleGraph.beta) (RuleGraph.shape RuleGraph.beta).
Proof. exact(Physical.builder RuleGraph.beta at_rule). Qed.
Print Assumptions at_rule.
Print Assumptions builder.
