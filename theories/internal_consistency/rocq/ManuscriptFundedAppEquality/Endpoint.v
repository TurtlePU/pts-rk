(** Dependent application congruence uses the classifier cut for the left
    argument and keeps both signed children at their original slots. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedAppEquality Require Left Join.
From ManuscriptFundedApplication Require Images Packed Replay.
From ManuscriptFundedStructural Require Stage Envelope.
From ManuscriptFundedReplay Require Rules.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation node:=RuleGraph.application_eq.
Local Abbreviation rn:=rename_term.
Lemma local:Stage.local node.
Proof.
 intros G mode e v s a ps n g tape w m Z h D pred use.
 pose(vis:=Left.visible D).
 pose(rhs:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ vis))))).
 pose(offset:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(Stage.geometry D)))))).
 eapply(Images.split G mode e w(a 7)(a 9)(w 18)Z(Stage.dest D) offset rhs).
 intros J f fn arg move shape op val.
 pose(D1:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ move D).
 pose(use1:=Envelope.next _ _ _ _ _ _ _ _ _ _ _ move use).
 eapply(Packed.read J mode (act f e)(Left.regs(act f w)(act f a))(Left.application(act f a))
   (Left.label(act f w))(rename_formula f Z) (Stage.tip D1) (Left.choose D1)).
 intros K u next m' A B f0 u0 lhs.
 pose(D2:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ next D1).
 apply(Envelope.finish _ _ _ _ _ _ _ _ _ (Envelope.next _ _ _ _ _ _ _ _ _ _ _ next use1)).
 apply(Join.write D2 (rn u(rn f h))m' A B f0 u0(rn u fn)(rn u arg)).
 - exact(next _ (move _ pred)).
 - destruct lhs as [nd ct name limits fields frow product urow domain].
   unfold Left.label in name;rewrite ArithmeticTypedSourceTreeViews.tj_rename in name.
   constructor;assumption.
 - pose proof(next _ shape)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh;exact sh.
 - pose proof(next _ op) as aop;rewrite Images.moved in aop;exact aop.
 - pose proof(next _ val) as aval;rewrite Images.moved in aval;exact aval.
Qed.
Theorem rule:Rules.at_rule node.
Proof. apply Envelope.rule,Stage.positive;[intro;cbn;lia|exact local]. Qed.
Print Assumptions rule.
