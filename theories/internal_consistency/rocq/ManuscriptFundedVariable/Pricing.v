(** Both visible images fit the syntax store even when the temporal raw
    checker is much wider. In cut mode the actual tape prices its donor. *)
From Stdlib Require Import List Lia.
From ManuscriptCutContext Require Context.
From ManuscriptCompactPrice Require Budget.
From ManuscriptPricedCuts Require Cut.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptFundedVariable Require Donor ContextChild View.
From ManuscriptFundedSource Require Fees.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppTips CutAppBase CutBranches.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTypedVariable ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Theorem image G mode e w tape seed t y
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))(fees:derives G(Fees.conditions e))
 (trace:derives G(CutFrames.traces mode e w tape seed))(src:le G t(Workspace.price(e 1)))
 (action:derives G(CutSpine.act_term mode e(w 5)(w 4)t y)):le G y(e 7).
Proof.
 destruct mode;[|exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 3 action)(Donor.images _ _ fees))].
 pose(prev:=and_right _ _ _(Context.from_frame G e geo setup true w tape seed trace)).
 pose(tip:=CutAppTips.certified _ true _ _ _ _ geo setup trace).
 pose(b:=Budget.limit G(e 1)(w 1)(CutAppBase.field _ _ w 1 ltac:(lia)tip)).
 pose(z:=Workspace.price(e 1)).
 assert(active:le G(w 4)z).
 { eapply transitive;[exact prev|];eapply transitive;[exact b|];eapply transitive;[apply Budget.fixed_height|].
   apply ArithmeticTermTowerBounds.height_monotone;lia. }
 pose(lift:=ArithmeticTermTowerBounds.increasing 2 G z).
 pose(cut:=Cut.accepted G(e 5)(e 6)(w 5)(w 4)t y z z(and_left _ _ _(and_left _ _ _ setup))action
  (transitive _ _ _ _ active lift)(transitive _ _ _ _ src lift)).
 pose(bill:=Workspace.pay G(Double.ceiling(Double.score(Var 0)(Var 0)))(fun _=>z)z ltac:(vm_compute;lia)(fun _=>reflexive _ _)).
 exact(transitive _ _ _ _ cut(transitive _ _ _ _ bill(transitive _ _ _ _
   (ArithmeticTermTowerBounds.height_monotone 512 1024 ltac:(lia) G(e 1))(and_left _ _ _ fees)))).
Qed.
Theorem wires G mode e w a tape seed y
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))(fees:derives G(Fees.conditions e))
 (trace:derives G(CutFrames.traces mode e w tape seed))(old:derives G(View.guard(e 1)(e 2)a))
 (seen:derives G(View.images mode e w a y)):
 (le G(w 16)(e 7)*le G(w 17)(e 7))%type.
Proof.
 pose(args:=and_right _ _ _(and_right _ _ _(and_right _ _ _ seen))).
 pose(N:=and_left _ _ _(and_right _ _ _(and_right _ _ _ old))).
 pose(L:=and_right _ _ _(and_right _ _ _(and_right _ _ _ old))).
 pose(idx:=Workspace.field _ _ _ _ _ 0 N);pose(ty:=Workspace.field _ _ _ _ _ 2 L).
 pose(pay:=Workspace.pay G(unary TVar(Var 0))(fun _=>a 4)(e 1) ltac:(vm_compute;lia)(fun _=>idx)).
 rewrite ArithmeticTypedVariable.unary_subst in pay.
 split.
 - exact(image G mode e w tape seed (unary TVar(a 4))(w 16) setup geo fees trace pay(and_left _ _ _ args)).
 - exact(image G mode e w tape seed (a 6)(w 17) setup geo fees trace
   (transitive _ _ _ _ ty(ArithmeticTermTowerBounds.increasing 256 G(e 1)))(and_right _ _ _ args)).
Qed.
Print Assumptions wires.
