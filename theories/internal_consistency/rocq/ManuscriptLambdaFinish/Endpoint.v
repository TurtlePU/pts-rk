(** Lambda congruence with an arbitrary changed domain. The codomain comes
    from the third literal child. The right body uses its own selected key. *)
From Stdlib Require Import List Lia.
From ManuscriptLambdaFinish Require BoardWrite.
From ManuscriptBinderSources Require Fields Intake.
From ManuscriptChangedBinders Require Window Funding Typed Change.
From ManuscriptBinderChangeInput Require Inputs.
From ManuscriptPhysicalLeftLambda Require Left.
From ManuscriptBinderBudget Require Wide.
From ManuscriptMeasuredRules Require Classifier.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation U:=(unary TSort).
Local Abbreviation op:=RuleGraph.lambda_eq.

Theorem lambda:Wide.at_rule Classifier.joint op.
Proof.
 apply Intake.lambda.
 intros G W R lo out a g k p q b S v rule ps c src mid guard inc old fee gd small actual.
 pose(h:=Inputs.clock false a p q b).
 pose(ds:=Intake.domains _ _ _ _ _ _ _ _ _ actual).
 pose(ts:=Intake.bodies _ _ _ _ _ _ _ _ _ actual).
 pose(tr:=Intake.family_tree _ _ _ _ _ _ _ _ _ actual).
 pose(D:=Inputs.lambda_family G W R lo a g k p q b S src mid guard inc old gd actual).
 pose(T:=Inputs.lambda_body G W R lo a g k p q b S src mid guard inc old gd actual).
 pose(fam:=Change.from_tree G lo S v p b h(v 6)(U(v 11))W R D
   (and_left _ _ _ ds)(and_right _ _ _ ds)src inc tr).
 pose(body:=Change.from_saved G lo S v p q h(v 9)(v 6) T
   (and_left _ _ _ ds)(and_right _ _ _ ds)(and_right _ _ _ ts)).
 pose(left:=Left.lambda G W R lo out a g k p q b src guard inc old fee actual).
 apply(BoardWrite.install G W R lo out S v p b h c);[|exact fee].
 exact(BoardWrite.Data _ _ _ _ _ _ _ _ _ _ _ src mid gd small inc(transitive _ _ _ _ old inc)
   (Window.wrap G(RuleGraph.label op a)(RuleGraph.key op a)ps)
   (Window.slot G(RuleGraph.key op a)ps 0 p eq_refl)
   (Window.slot G(RuleGraph.key op a)ps 2 b eq_refl)
   (Intake.domain_tree _ _ _ _ _ _ _ _ _ actual)tr(and_left _ _ _ ds)(and_right _ _ _ ds)fam body left).
Qed.
Print Assumptions lambda.
