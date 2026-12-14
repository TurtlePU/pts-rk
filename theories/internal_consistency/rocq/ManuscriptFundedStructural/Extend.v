(** Replay the declaration child when the source ends at a binder edge.
    At either tape base the destination context is the supplied context seed. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticBinaryConstructors.
From ManuscriptFundedStructural Require Empty Stage Envelope Visible Last Peel Previous ExtendStep.
From ManuscriptCutScope Require Tip.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedReplay Require Rules.
From ManuscriptFormationGraph Require CutFrames CutSpine CutPlan CutAppBase CutAppTips RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundLogic.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation node:=RuleGraph.extend.
Local Abbreviation rn:=rename_term.
Lemma base_ren mode e w f:rn f(CutSpine.tip(Peel.start mode e w))=CutSpine.tip(Peel.start mode(act f e)(act f w)).
Proof. destruct mode;unfold Peel.start,CutAppBase.base,CutAppTips.borrowed,CutSpine.tip,CutSpine.state;
 cbn [nth];rewrite ArithmeticTypedSourceApplicationRules.codes_rename;cbn [map];try rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma next_ren z f:rn f(CutSpine.next z)=CutSpine.next(act f z).
Proof. unfold CutSpine.next,CutSpine.state;rewrite ArithmeticTypedSourceApplicationRules.codes_rename;cbn[map];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma link_ren mode e v k x y f:rename_formula f(CutSpine.link mode e v k x y)=
 CutSpine.link mode(act f e)(act f v)(rn f k)(rn f x)(rn f y).
Proof. rewrite <-!CutSpine.link_at,call_ren,map_app;unfold front;rewrite map_map;reflexivity. Qed.
Section Site.
Context {G mode e v s a ps n g tape w m}(D:Stage.data G node mode e v s a ps n g tape w m).
Context {h Z}(pred:derives G(Eq(Succ h)s))(use:Envelope.consume G node mode e v s a ps Z).
Lemma at_edge j z x y (prev:derives G(Eq(Succ j)(w 5)))(seen:derives G(Last.point e tape j x))
 (same:derives G(Eq y(CutSpine.tip w)))(link:derives G(CutSpine.link mode e z j x y)):derives G Z.
Proof.
 pose(path:=Peel.active _ _ _ _ _ _ (Stage.history D)).
 eapply(Previous.shorten G mode e tape _ (w 5) (CutSpine.tip w) j z x y Z path prev seen link).
 intros J f mv U prefix;rewrite base_ren in prefix.
 pose(nextD:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv D).
 pose(trace:=Previous.restore J mode(act f e)(act f w)(rn f tape)(rn f(v 6))(rn f j)(act f z)U(Stage.history nextD)prefix).
 pose proof(mv _ (Empty.aligned _ _ _ _ _ _ _ _ same link))as align;cbn [rename_formula]in align;rewrite Last.tip_ren,next_ren in align.
 pose proof(mv _ link)as action;rewrite link_ren in action.
 apply(Envelope.finish _ _ _ _ _ _ _ _ _ (Envelope.next _ _ _ _ _ _ _ _ _ _ _ mv use)).
 exact(ExtendStep.replay nextD align action trace(rn f h)(mv _ pred)).
Qed.
End Site.
Section Site.
Context {G mode e v s a ps n g tape w m}(D:Stage.data G node mode e v s a ps n g tape w m).
Context {h Z}(pred:derives G(Eq(Succ h)s))(use:Envelope.consume G node mode e v s a ps Z).
Lemma choose:derives G Z.
Proof.
 pose(hist:=Stage.history D);pose(path:=Peel.active _ _ _ _ _ _ hist).
 eapply(Peel.cases G mode e tape _ _ _ Z path).
 - pose(view:=Visible.context G mode e w(a 3)(binary GExtend(a 1)(a 4))(v 3)(Stage.syntax D)).
   match goal with |-derives (?A::G) _=>assert(cons:Envelope.consume (A::G) node mode e v s a ps Z)
    by(intros J f ins plan;apply(use J f);[intros F H;apply ins,under,H|exact plan]) end.
   apply(Envelope.finish _ _ _ _ _ _ _ _ _ cons),CutPlan.Base;[right;reflexivity|].
   eapply Peel.base_context;[apply under,hist|apply here|apply under;exact(and_right _ _ _(and_right _ _ _ view))].
 - intros J f mv j z x y pre seen same link;rewrite Last.tip_ren in same.
   exact(@at_edge J mode(act f e)(act f v)(rn f s)(act f a)(map(rn f)ps)(rn f n)(rn f g)(rn f tape)(act f w)(rn f m)
     (Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv D)(rn f h)(rename_formula f Z)(mv _ pred)
     (Envelope.next _ _ _ _ _ _ _ _ _ _ _ mv use)j z x y pre seen same link).
Qed.
End Site.
Theorem rule:Rules.at_rule node.
Proof. apply Envelope.rule,Stage.positive;[intro;cbn;lia|].
 intros G mode e v s a ps n g tape w m Z h D pred use;exact(choose D pred use).
Qed.
Print Assumptions rule.
