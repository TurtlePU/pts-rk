(** Price both binder depths from the original beta rule and the actual tape.
    The original successor-code guard pays the strictly greater crossing. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedBetaEndpoint Require Incoming.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedBeta Require Site.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFormationGraph Require CutFrames CutAppView CutBranches RuleGraph.
From ManuscriptCutScope Require Board.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptCutContext Require Schedule Context.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionOrder ArithmeticTermTowerBounds ArithmeticSuccessorDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition read G mode e v w a tape n g
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))(root:derives G(Original.data e n g))
 (layout:derives G(Incoming.layout mode e v w a tape))(old:derives G(RuleGraph.guard(e 1)(e 2)RuleGraph.beta a)):
 Depth.facts G mode e w n(a 2).
Proof.
 pose(acts:=CutAppView.read G true mode e w a(v 3)(and_right _ _ _ layout)).
 pose(num:=Board.original_number G true a(e 1)(e 2)old).
 pose(cur:=two_equal _ _ _ _ _ _ _ _ (and_left _ _ _ acts)(eq_reflexivity _ _)num).
 eapply(Depth.from_frame G mode e w tape(v 6)n(a 2)setup geo(and_left _ _ _ layout));[part root|part root|exact cur].
Qed.
Definition strict G mode e w n a (original:derives G(RuleGraph.guard(e 1)(e 2)RuleGraph.beta a))
 (at_depth:Depth.facts G mode e w n(a 2)):le G(Succ(w 5))(e 1).
Proof.
 pose(upper:=Workspace.field _ _ _ _ _ 1(snd(Site.grades G(e 1)(e 2)a original))).
 pose(cut:=Depth.cutoff at_depth);eapply transitive;[|exact upper];apply ArithmeticSuccessorDeductions.successor_monotone.
 destruct mode;[|exact cut]. eapply right_equality;[apply ArithmeticEquality.symmetry;exact(Depth.alignment at_depth)|apply successor_right;exact cut].
Qed.
Definition small G mode e w a n g(root:derives G(Original.data e n g))(old:derives G(RuleGraph.guard(e 1)(e 2)RuleGraph.beta a))
 (at_depth:Depth.facts G mode e w n(a 2)):le G(Incoming.value mode w a n)(Add(e 1)(e 1)).
Proof.
 destruct mode;apply ArithmeticAdditionOrder.monotone.
 - exact(Workspace.field _ _ _ _ _ 1(and_left _ _ _ root)).
 - exact(Depth.crossings at_depth).
 - exact(Workspace.field _ _ _ _ _ 1(Board.original_number G true a _ _ old)).
 - exact(and_right _ _ _(Depth.amount at_depth)).
Qed.
Definition stage G j x y (h:j<=1024)(space:le G(it 1024 x)y):le G(it j x)y.
Proof. exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone _ _ h G x)space). Qed.
Definition context_fee G e (fees:derives G(Incoming.fees e)):le G(Context.fee(e 1)(e 19))(e 7).
Proof. eapply transitive;[apply Schedule.canonical;eapply right_equality;[part fees|apply reflexive]|].
 apply stage;[vm_compute;lia|part fees]. Qed.
