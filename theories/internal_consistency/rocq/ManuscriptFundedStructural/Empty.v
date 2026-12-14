(** Empty source contexts can occur only at the base of the active tape. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTreeDeductions ArithmeticClauseInvariant ArithmeticTreeCodes.
From ManuscriptFundedStructural Require Envelope Visible Last Peel.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedReplay Require Rules.
From ManuscriptCutTip Require TipState Step.
From ManuscriptFormationGraph Require CutFrames CutSpine CutPlan RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Lemma aligned G mode e w k v a b (eq:derives G(Eq b(CutSpine.tip w)))
 (link:derives G(CutSpine.link mode e v k a b)):derives G(Eq(CutSpine.tip w)(CutSpine.next v)).
Proof. eapply ArithmeticEquality.transitivity;[apply ArithmeticEquality.symmetry;exact eq|].
 exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ link))). Qed.
Lemma base G mode e w tape seed y (tr:derives G(CutFrames.traces mode e w tape seed))
 (old:derives G(Eq(atom GEmpty)(w 1)))(out:derives G(Eq y(cj(w 2)(w 3)))):derives G(Eq seed y).
Proof.
 eapply(Peel.cases G mode e tape _ _ _ _ (Peel.active _ _ _ _ _ _ tr)).
 - eapply Peel.base_context;[apply under,tr|apply here|apply under,out].
 - intros J f mv j v a b pred seen eq link;rewrite Last.tip_ren in eq.
   pose(ep:=aligned J mode(act f e)(act f w)j v a b eq link).
   pose(e1:=TipState.coordinate J(act f w)(Step.next v)1 ltac:(lia) ep).
   apply false_elim;eapply(ArithmeticTreeDeductions.unary_small J GExtend _ (ArithmeticTreeCodes.tag_number GEmpty));[cbn;lia|].
   apply ArithmeticEquality.symmetry;eapply ArithmeticEquality.transitivity;[exact(mv _ old)|exact e1].
Qed.
Theorem rule:Rules.at_rule RuleGraph.empty.
Proof.
 apply Envelope.rule;intros G mode e v s a ps n g tape w m Z setup geo req root fees fit tr syn number ctx gd tests kids use.
 pose(vis:=Visible.context G mode e w(nc 0)(atom GEmpty)(v 3)syn).
 apply(Envelope.finish _ _ _ _ _ _ _ _ _ use).
 apply CutPlan.Base;[left;reflexivity|].
 exact(base _ _ _ _ _ _ _ tr(and_left _ _ _(and_right _ _ _ vis))(and_right _ _ _(and_right _ _ _ vis))).
Qed.
Print Assumptions rule.
