(** A contextual step on a demanded operand changes both the head observation
    and the remaining bank. Both calls retain exactly the same step code. *)
From Stdlib Require Import List Lia.
From ObserverContextWalk Require Export Frames.
From ManuscriptRawObservation Require ArgumentCases.
From ObserverExpansion Require Rows.
From ManuscriptCostedContext Require PaidContext.
From ManuscriptObservationCost Require Views.
From ObserverForwardCost Require WeightViews CostLinks.
From PTSrk.SelfConsistency Require Import ArithmeticTreeDeductions ArithmeticPairDeductions ArithmeticDigitBounds ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation empty:=(atom GEmpty).
Lemma nil_weight G e p k (M:derives G(old_cost e))(W:derives G(CostLinks.weight(currency e)false empty empty p k)):
 derives G(And (Eq Zero p)(Eq Zero k)).
Proof. eapply (Views.inspect G (e 7) Zero Zero (e 8) false false false [empty;empty;p;k] _ M W);
 intros i inc J f move F C;destruct i;cbn [Views.group In] in inc;try solve [exfalso;intuition discriminate].
 - apply and_intro;[exact(F 2)|exact(F 3)].
 - apply false_elim;eapply (ArithmeticTreeDeductions.pair_small _ _ _ (tag_number GEmpty) ltac:(cbn;lia));exact(F 1).
Qed.
Lemma transform G e a E t u q d p k (M:derives G(premises e))(I:derives G(input e false a E t q d p k))
 (shape:Rows.fits G (external e)[a;E;u])(cap:derives G(Le k(e 13)))(L:changes G e d true t u)(R:changes G e d false t u):
 derives G(result e false a E u q p k).
Proof.
 pose proof (and_right _ _ _ I:derives G(CostLinks.weight(currency e)false q d p k)) as W.
 eapply ArgumentCases.split_args;[|exact(and_left _ _ _ I)| |];[take M| |].
 - intros J f move Q D;goal_result;carry move M;carry_weight move W;lift_shape move shape.
   pose (w:=weight_fields J (act f e) false _ _ _ _ _ _ Q D W).
   pose (z:=nil_weight J (act f e) _ _ (and_left _ _ _(and_right _ _ _(and_right _ _ _ M))) w).
   eapply cast_result;[apply eq_reflexivity|exact Q|exact(and_left _ _ _ z)|exact(and_right _ _ _ z)|].
   eapply PaidContext.nil;[take M|exact shape].
 - intros J f r xs a0 ds move Q D head tail;goal_result;carry move M;carry_weight move W;lift_shape move shape;carry move cap;lift_site move L;lift_site move R.
   pose (w:=weight_fields J (act f e) false _ _ _ _ _ _ Q D W).
   eapply WeightViews.cons;[|exact w|];[take M|].
   intros K g v x h j lift eqp eqk hd tl;clear w;goal_result;carry lift M;carry lift cap;carry lift Q;carry lift D;carry_obs lift head;carry_obs lift tail;lift_site lift L;lift_site lift R;lift_shape lift shape.
   eapply cast_result;[apply eq_reflexivity|exact Q|exact eqp|exact eqk|].
   pose (budget:=left_equality _ _ _ _ (symmetry _ _ _ eqk) cap).
   eapply PaidContext.cons;[take M|exact shape| | |exact budget].
   + eapply apply_here;[exact L|eapply right_equality;[exact D|apply ArithmeticPairDeductions.left_bound]|apply and_intro;[exact head|exact hd]|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact budget]].
   + eapply apply_here;[exact R|eapply right_equality;[exact D|apply ArithmeticPairDeductions.right_bound]|apply and_intro;[exact tail|exact tl]|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact budget]].
Qed.
Print Assumptions transform.
