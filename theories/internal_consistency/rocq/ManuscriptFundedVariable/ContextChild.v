(** The variable's sole recursive child is the original context occurrence.
    Its visit uses the current tape and the context already held there. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppTips CutAppBase CutBranches CutPlan RuleGraph.
From ManuscriptFundedFrame Require Frame Port.
From ManuscriptFundedApplication Require Payment.
From ManuscriptFundedSource Require Fees.
From ManuscriptFundedVariable Require View.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallCongruence ArithmeticTermTowerBounds
 ArithmeticTypedVariable ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Lemma same G e(geo:derives G(CutFrames.geometry e)):derives G(Eq(e 5)(e 0)).
Proof. exact(ArithmeticEquality.symmetry _ _ _(and_left _ _ _(and_right _ _ _ geo))). Qed.
Lemma floor G e h (height:h<=1024)(geo:derives G(CutFrames.geometry e))(fees:derives G(Fees.conditions e)):
 le G(it h(e 7))(e 0).
Proof. apply(right_equality _ _ _ _(same G e geo));eapply transitive;
 [apply ArithmeticTermTowerBounds.height_monotone;exact height|exact(and_left _ _ _(and_right _ _ _ fees))]. Qed.
Lemma width G e(geo:derives G(CutFrames.geometry e)):le G(e 1)(e 7).
Proof. exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geo))))). Qed.
Theorem port G mode e v s w tape a c m
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))(fees:derives G(Fees.conditions e))
 (state:derives G(CutState.ready Frame.rel mode e v s))
 (fields:forall i,i<19->le G(w i)(e 0))(trace:derives G(CutFrames.traces mode e w tape(v 6)))
 (crossed:le G(w 5)(e 1))(syntax:derives G(View.images mode e w a(v 3)))
 (num:derives G(fact(e 6)(Succ(e 5))Natural[w 2;m]))(ctx:derives G(fact(e 6)(Succ(e 5))Context[m;w 3]))
 (src:derives G(fact(e 2)(Succ(e 1))Tree[c;cj(a 0)(a 1)])):
 CutBranches.port G Frame.rel mode e v c(cj(a 0)(a 1))(cj(w 2)(w 3)).
Proof.
 pose(wb:=width G e geo);pose(cert:=CutAppTips.certified _ _ _ _ _ _ geo setup trace).
 pose(vv:=fun i=>match i with 0=>w 2|_=>w 3 end).
 assert(fit:Workspace.small G vv(e 7)).
 { intros [|i];[exact(CutAppBase.field _ _ w 2 ltac:(lia)cert)|exact(CutAppBase.field _ _ w 3 ltac:(lia)cert)]. }
 pose(pay:=Workspace.pay G(cj(Var 0)(Var 1))vv(e 7) ltac:(vm_compute;lia)fit).
 unfold cj in pay;rewrite ArithmeticTypedVariable.unary_subst,ArithmeticCallSyntax.pair_subst in pay.
 apply(Port.port G mode e v s c _ _ tape state setup (same _ _ geo) src
   (transitive _ _ _ _ wb(floor _ _ 0 ltac:(lia) geo fees))
   (transitive _ _ _ _ pay(floor _ _ 256 ltac:(lia) geo fees))
   (Payment.tape _ _ _ _ _ _ trace crossed wb(floor _ _ 261 ltac:(lia) geo fees))).
 eapply(Frame.request _ mode e w tape _ _ (v 6)m fields trace);[|exact num|exact ctx].
 apply or_left,and_intro;[|apply eq_reflexivity].
 unfold cj,unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal].
 - exact(and_left _ _ _ syntax).
 - exact(and_left _ _ _(and_right _ _ _ syntax)).
Qed.
Print Assumptions port.
