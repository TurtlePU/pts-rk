(** Every superedge starting at any digit of a funded greedy history can
    be replayed in one common graph at the fixed destination digit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticTowerFixedIteration
 ArithmeticWorkerBodyEnvironment ArithmeticParallelRoundResources ArithmeticParallelPassData ArithmeticParallelPassBounds ArithmeticParallelPassObservation
 ArithmeticTypedSourceParallelDigits ArithmeticTypedSourceSuperReplayHeight ArithmeticTypedSourceSuperReplaySupply ArithmeticSuperdevelopment ArithmeticWorkerBodyParallelProgram
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticNormalHistorySyntax ArithmeticTermTowerBounds ArithmeticSourceBinderLayout ArithmeticAdditionAssociativity ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticProductComparison ArithmeticDigitBounds ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticSourceModelWitnesses.
Module ArithmeticTypedSourceSuperStripBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation adv:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation super:=ArithmeticSuperdevelopment.model.
Local Abbreviation original:=ArithmeticCheckerFacts.model.
Local Abbreviation scope:=ArithmeticParallelPassData.scope.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation segment:=ArithmeticTowerSyntax.segment.
Definition commute o G j i:derives G (Eq (adv o (last j i)) (last (adv o j) i)).
Proof.
 eapply ArithmeticEquality.transitivity;[apply ArithmeticTowerFixedIteration.advance_add|].
 unfold last;eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionAssociativity.associative|].
 eapply ArithmeticEquality.transitivity;[apply addition_right,ArithmeticAdditionOrder.commutative|].
 eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticAdditionAssociativity.associative|apply addition_left,symmetry,ArithmeticTowerFixedIteration.advance_add].
Defined.
Definition margin o b (K:o<=b) G j i r s (I:derives G (Le i r)) (L:derives G (Le (last (adv b j) r) s)):
 derives G (Le (adv o (last j i)) s).
Proof.
 eapply transitive;[|exact L];eapply left_equality;[apply symmetry,commute|].
 unfold last;apply ArithmeticAdditionOrder.monotone;[|apply ArithmeticProductComparison.monotone;[apply reflexive|exact I]].
 eapply left_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|];eapply right_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|].
 apply ArithmeticAdditionOrder.right_monotone;exact (ArithmeticTreeDeductions.numeral_order o b K G).
Defined.
Definition enough G h M b T s c j v (S:derives G (segment h M b T)) (D:derives G (digitF T b j v)) (E:derives G (digitF T b s c))
 (L:derives G (Le (adv 299 j) s)) (B:derives G (Le s h)):derives G (Le (it 299 v) c).
Proof. eapply ArithmeticWorkerBodyEnvironment.digit_order;[exact S|exact L|exact B|eapply ArithmeticParallelRoundResources.jump;[exact S|eapply transitive;[exact L|exact B]|exact D]|exact E]. Defined.
Theorem edge G h M b T start s c p V C R Q W A N H n t x v (S:derives G (segment h M b T)) (R0:derives G (ready M p))
 (MR:derives G (original C R (Succ C))) (MS:derives G (super V R (Succ C) Q)) (MN:derives G (original A N (Succ A))) (MH:derives G (super W N (Succ A) H))
 (L:derives G (Le (adv 299 start) s)) (B:derives G (Le s h)) (D:derives G (digitF T b start x)) (E:derives G (digitF T b s c))
 (X:derives G (Le (Add n t) x)) (SC:derives G (scope M p n t)) (CW:derives G (Le c W)) (CA:derives G (Le c A)) (F:derives G (pass V Q n t v)):
 derives G (pass W H n t v).
Proof.
 pose proof (enough _ _ _ _ _ _ _ _ _ S D E L B) as K.
 eapply ArithmeticTypedSourceSuperReplayHeight.restrict;[exact MR|exact MS|exact MN|exact MH|eapply transitive;[exact K|exact CW]|
 eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone 232 299);lia|eapply transitive;[exact K|exact CA]]|
 eapply and_left;do 2 eapply and_right;exact R0|exact X|exact SC|exact F].
Qed.
Theorem digit G h M b T j w stop c p q V C R Q W A N H n t y r L k i z v
 (S:derives G (segment h M b T)) (MP:derives G (ready M p)) (MQ:derives G (frame q))
 (MR:derives G (original C R (Succ C))) (MS:derives G (super V R (Succ C) Q)) (MN:derives G (original A N (Succ A))) (MH:derives G (super W N (Succ A) H))
 (room:derives G (Le (last (adv 306 j) r) stop)) (bound:derives G (Le stop h))
 (src:derives G (digitF T b j w)) (dest:derives G (digitF T b stop c))
 (X:derives G (Le (Add n t) w)) (SC:derives G (scope M p n t)) (CW:derives G (Le c W)) (CA:derives G (Le c A))
 (Hist:derives G (ArithmeticNormalHistorySyntax.history (q 0) (q 5) n t y r L))
 (I:derives G (Eq (Add k i) r)) (Z:derives G (digitF L (Succ (q 0)) k z)) (F:derives G (pass V Q n z v)):derives G (pass W H n z v).
Proof.
 assert (ir:derives G (Le i r)) by (eapply right_equality;[exact I|apply ArithmeticDigitBounds.extend_left]).
 pose proof (margin 299 306 ltac:(lia) G j i r stop ir room) as last0.
 pose proof (transitive _ _ _ _ (margin 0 306 ltac:(lia) G j i r stop ir room) bound) as here0.
 pose proof (ArithmeticTowerRowSyntax.node_digits _ _ _ _ _ (ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ S here0)) as fresh.
 pose proof (renaming _ _ Datatypes.S S) as ss;rewrite ArithmeticTowerRowSyntax.segment_rename in ss.
 pose proof (renaming _ _ Datatypes.S MP) as mp;rewrite ArithmeticParallelPassBounds.ready_rename in mp.
 pose proof (renaming _ _ Datatypes.S MQ) as mq;rewrite ArithmeticParallelPassObservation.frame_rename in mq.
 pose proof (renaming _ _ Datatypes.S MR) as mr;rewrite ArithmeticCheckerFacts.model_rename in mr.
 pose proof (renaming _ _ Datatypes.S MS) as ms;rewrite ArithmeticSuperdevelopment.model_rename in ms.
 pose proof (renaming _ _ Datatypes.S MN) as mn;rewrite ArithmeticCheckerFacts.model_rename in mn.
 pose proof (renaming _ _ Datatypes.S MH) as mh;rewrite ArithmeticSuperdevelopment.model_rename in mh.
 pose proof (renaming _ _ Datatypes.S src) as ds;rewrite bounded_digit_rename in ds.
 pose proof (renaming _ _ Datatypes.S dest) as dt;rewrite bounded_digit_rename in dt.
 pose proof (renaming _ _ Datatypes.S X) as xx;cbn [rename_formula rename_term] in xx.
 pose proof (renaming _ _ Datatypes.S SC) as sc;rewrite ArithmeticParallelPassData.scope_rename in sc.
 pose proof (renaming _ _ Datatypes.S Hist) as hh;rewrite ArithmeticNormalHistorySyntax.history_rename in hh.
 pose proof (renaming _ _ Datatypes.S I) as ii;cbn [rename_formula rename_term] in ii.
 pose proof (renaming _ _ Datatypes.S Z) as zz;rewrite bounded_digit_rename in zz.
 pose proof (renaming _ _ Datatypes.S F) as ff;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in ff.
 pose proof (renaming _ _ Datatypes.S last0) as look;cbn [rename_formula] in look;rewrite ArithmeticTowerFixedIteration.advance_rename in look.
 pose proof (renaming _ _ Datatypes.S here0) as top;cbn [rename_formula] in top.
 eapply ex_elim;[exact fresh|];unfold shift_formula;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename.
 match goal with |-derives (?F0::?K) _=>pose proof (and_right _ _ _ (here K F0)) as front;
 pose proof (ArithmeticTypedSourceParallelDigits.digit (F0::K) (act Datatypes.S p) (act Datatypes.S q) (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term n) (shift_term t) (shift_term y) (shift_term r) (shift_term L) (shift_term j) (shift_term w) (shift_term k) (shift_term i) (shift_term z) (Var 0)
 (under _ F0 _ mp) (under _ F0 _ mq) (under _ F0 _ ss) (under _ F0 _ top) (under _ F0 _ hh) (under _ F0 _ ds) front (under _ F0 _ xx) (under _ F0 _ sc) (under _ F0 _ ii) (under _ F0 _ zz)) as data end.
 eapply (edge _ _ _ _ _ _ _ _ (act Datatypes.S p));[apply under;exact ss|apply under;exact mp|apply under;exact mr|apply under;exact ms|apply under;exact mn|apply under;exact mh|
 apply under;exact look|apply under;exact (renaming _ _ Datatypes.S bound)|exact front|apply under;exact dt|
 eapply and_left;exact data|eapply and_right;exact data|apply under;exact (renaming _ _ Datatypes.S CW)|apply under;exact (renaming _ _ Datatypes.S CA)|apply under;exact ff].
Qed.
End ArithmeticTypedSourceSuperStripBudget.
Print Assumptions ArithmeticTypedSourceSuperStripBudget.digit.
