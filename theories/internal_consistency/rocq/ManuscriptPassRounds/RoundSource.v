(** Use the 814*l source reservation and the parent's literal stage budget.
    The initial raw model can already live in a previously funded digit. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticAdditionAssociativity ArithmeticBoundedDigits
 ArithmeticBoundedDigitSubstitution ArithmeticSourceModelWitnesses ArithmeticTowerRowSyntax ArithmeticWorkerBodyEnvironment ArithmeticSuccessorDeductions.
From ManuscriptArithmeticPass Require RawViews Workspace.
From ManuscriptPassSize Require RankWindow LiteralStages TraceWindow StageBudget.
From ManuscriptFixedPass Require Allocation.
From ManuscriptPassRounds Require Export RoundRun.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition start_position start l:=Add(Add start(TraceWindow.source_levels l)) RoundSlot.rate.
Definition scheduled k low w R n s labels h M b T start l:=RoundRun.job k low w R n s labels h M b T (start_position start l).
Lemma final_position G k low w R n s labels h M b T start l:
 derives G(Eq(index(params(scheduled k low w R n s labels h M b T start l))k)(LiteralStages.index start l k)).
Proof.
 eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionAssociativity.associative|].
 apply addition_right;eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionOrder.commutative|apply symmetry,arithmetic,multiplication_successor].
Qed.
Theorem from_previous G W original p c t l h M b T start v pre vpre w R n s labels low k
 (frame:derives G(RankWindow.input W original p c t l h M b T start v))(number:derives G(Le k(Succ c)))
 (old_digit:derives G(digit T b pre vpre))(before:derives G(Le pre(start_position start l)))(covered:derives G(Le w vpre))
 (degrees:derives G(Le(Add low k)(Succ w)))(raw:derives G(RawViews.old w R))
 (subject:derives G(RawViews.sc w R n s))(label:derives G(RawViews.sc w R n labels)):
 derives G(result(scheduled k low w R n s labels h M b T start l)).
Proof.
 pose(job:=scheduled k low w R n s labels h M b T start l).
 pose(F:=and_right _ _ _ (and_right _ _ _ frame)). pose(sg:=and_left _ _ _ F).
 assert(last:derives G(Le(index(params job)k)h)).
 { eapply left_equality;[apply symmetry,final_position|exact(LiteralStages.fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame number)]. }
 pose(room:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ (start_position start l) _) last).
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ _ _ sg room);intros J f a m B D;rewrite result_ren.
 pose(width_at:=ArithmeticWorkerBodyEnvironment.digit_order J (rn f h)(rn f M)(rn f b)(rn f T)(rn f pre)(rn f(start_position start l))
  (rn f vpre)a ltac:(pose proof(m _ sg)as z;rewrite ArithmeticTowerRowSyntax.segment_rename in z;exact z) (m _ before)(m _ room)
  ltac:(pose proof(m _ old_digit)as z;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in z;exact z) D).
 apply(RoundRun.construct _ _ a). apply and_intro;[pose proof(m _ sg)as z;rewrite ArithmeticTowerRowSyntax.segment_rename in z;exact z|].
 apply and_intro;[exact D|apply and_intro;[exact(transitive _ _ _ _ (m _ covered) width_at)|apply and_intro]].
 - pose proof(m _ last)as z;cbn [rename_formula] in z;rewrite index_ren in z.
   unfold index in z|-*;exact z.
 - apply and_intro;[exact(m _ degrees)|]. apply and_intro;[pose proof(m _ raw)as z;rewrite Allocation.old_ren in z;exact z|].
   apply and_intro;[pose proof(m _ subject)as z;rewrite RawViews.sc_ren in z;exact z|pose proof(m _ label)as z;rewrite RawViews.sc_ren in z;exact z].
Qed.
Theorem all_degrees G W R p c t l h M b T start v n s labels
 (frame:derives G(RankWindow.input W R p c t l h M b T start v))
 (subject:derives G(RawViews.sc W R n s))(label:derives G(RawViews.sc W R n labels)):
 derives G(result(scheduled(Succ c)Zero W R n s labels h M b T start l)).
Proof. pose(F:=and_right _ _ _ (and_right _ _ _ frame)).
 eapply(from_previous _ _ _ _ _ _ _ _ _ _ _ _ _ start v);[exact frame|apply reflexive|exact(and_left _ _ _ (and_right _ _ _ F))| |
 exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ F)))| |exact(and_left _ _ _ frame)|exact subject|exact label].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticAdditionCancellation.extend_right].
 - eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|]. apply ArithmeticSuccessorDeductions.successor_monotone.
   exact(Workspace.field _ _ _ _ _ 0 (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ frame)))).
Qed.
Print Assumptions from_previous.
Print Assumptions all_degrees.
