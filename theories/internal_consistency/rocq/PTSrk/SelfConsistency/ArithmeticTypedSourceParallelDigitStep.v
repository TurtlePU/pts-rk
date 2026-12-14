(** One arbitrarily presented genuine history edge inherits the local
    26-row estimate by cross-table functionality. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticNumericEnvelopes ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticCheckerFacts
 ArithmeticTypedSourceParallelDigitSyntax ArithmeticParallelRoundResources ArithmeticParallelPassBounds ArithmeticParallelPassShared ArithmeticParallelPassData
 ArithmeticParallelPassFunctionality ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticTowerFixedIteration
 ArithmeticWorkerBodyParallelProgram ArithmeticFusedZeroFrameWitnesses ArithmeticTermTowerBounds ArithmeticNormalHistoryRows ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal
 ArithmeticParallelHistoryInvariant ArithmeticParallelHistoryInvariantSyntax ArithmeticCallBounds.
Module ArithmeticTypedSourceParallelDigitStep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
 ArithmeticTypedSourceParallelDigitSyntax.ArithmeticTypedSourceParallelDigitSyntax.
Local Abbreviation ren f:=(maps (rename_term f)).
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation advance:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation iterate:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation actual:=ArithmeticParallelPassObservation.actual.
Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Definition edge G P p q w u v (SY:syn P=p 2) (R:derives G (ready (maximum P) p)) (N:derives G (frame q))
 (W:derives G (Le w (maximum P))) (F:derives G (fits P u w)) (A:derives G (actual q (depth P) u v)):
 derives G (fits P v (iterate 26 w)).
Proof.
 pose proof (and_right _ _ _ F) as S;unfold scope in S;rewrite SY in S.
 pose proof (ArithmeticParallelPassShared.sweep G (maximum P) p w (depth P) u R W (and_left _ _ _ F) S) as K.
 pose proof (renaming _ _ Datatypes.S R) as r;rewrite ArithmeticParallelPassBounds.ready_rename in r.
 pose proof (renaming _ _ Datatypes.S N) as n;rewrite ArithmeticParallelPassObservation.frame_rename in n.
 pose proof (renaming _ _ Datatypes.S A) as a;rewrite ArithmeticParallelPassObservation.actual_rename in a.
 eapply ex_elim;[exact K|];unfold shift_formula;rewrite fits_rename,ArithmeticTermTowerBounds.iterate_rename.
 match goal with |-derives (?F0::?C) _=>pose proof (and_right _ _ _ (here C F0)) as item end.
 eapply (transfer _ (ren Datatypes.S P) (Var 0));[eapply (ArithmeticParallelPassFunctionality.agree _ (shared (shift_term (maximum P)) (act Datatypes.S p)) (act Datatypes.S q));[apply ArithmeticTypedSourceParallelContractum.shared_model,under;exact r|apply under;exact n|eapply and_left;exact item|apply under;exact a]|
 apply eq_reflexivity|apply and_intro;[do 2 eapply and_right;exact item|unfold scope;cbn [maps syn];rewrite SY;eapply and_left;eapply and_right;exact item]].
Defined.
Definition history_config P q:=ArithmeticParallelHistoryInvariantSyntax.Config (carrier P) (q 5) (depth P) (digits P) (length P) (value P) (ArithmeticParallelHistoryInvariantSyntax.Pinned (value P)).
Definition rows P q:=ArithmeticNormalHistorySyntax.rows (carrier P) (q 5) (depth P) (digits P) (length P).
Definition segment P h:=ArithmeticTowerSyntax.segment h (maximum P) (base P) (tower P).
Lemma rows_rename P q f:rename_formula f (rows P q)=rows (ren f P) (act f q).
Proof. apply ArithmeticNormalHistorySyntax.rows_rename. Qed.
Lemma segment_rename P h f:rename_formula f (segment P h)=segment (ren f P) (rename_term f h).
Proof. apply ArithmeticTowerRowSyntax.segment_rename. Qed.
Definition next G P p q h i j w u (SY:syn P=p 2) (CA:carrier P=q 0)
 (M:derives G (ready (maximum P) p)) (N:derives G (frame q)) (S:derives G (segment P h)) (T:derives G (Le (target P) h))
 (H:derives G (rows P q)) (I:derives G (at_round P i))
 (J:derives G (Eq (last j (Succ i)) (target P))) (L:derives G (Le (Add (offset P) (Succ i)) (length P)))
 (D:derives G (digitF (tower P) (base P) j w)) (V:derives G (digitF (digits P) (Succ (carrier P)) (Add (offset P) (Succ i)) u))
 (F:derives G (fits P u w)):derives G (fits P (value P) (cap P)).
Proof.
 pose (t:=Add (offset P) i).
 pose proof (arithmetic G _ (addition_successor (offset P) i)) as A.
 pose proof (left_equality _ _ _ _ A L) as L1.
 pose proof (ArithmeticTowerRowSyntax.digit_index _ _ _ _ _ _ A V) as V1.
 assert (J1:derives G (Eq (last (advance 26 j) i) (target P))) by
 (eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticParallelRoundResources.split_room|exact J]).
 assert (Room:derives G (Le (advance 26 j) h)) by
 (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply left_equality;[apply symmetry;exact J1|exact T]]).
 pose proof (ArithmeticParallelRoundResources.jump 26 _ _ _ _ _ _ _ S Room D) as D1.
 assert (Lej:derives G (Le j h)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply left_equality;[apply symmetry;exact J|exact T]]).
 pose proof (and_left _ _ _ (ArithmeticTowerRowSyntax.node_value _ _ _ _ _ _ (ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ S Lej) D)) as W.
 pose proof (and_left _ _ _ (ArithmeticTowerRowSyntax.node_value _ _ _ _ _ _ (ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ S Room) D1)) as W1.
 pose proof (transitive _ _ _ _ Room (and_left _ _ _ S)) as Jbound.
 eapply (ArithmeticParallelHistoryInvariant.open_previous G (history_config P q) t u);[exact L1|exact H|exact V1|].
 intros K f m v vv av;rewrite fits_rename.
 pose proof (m _ M) as mm;rewrite ArithmeticParallelPassBounds.ready_rename in mm.
 pose proof (m _ N) as nn;rewrite ArithmeticParallelPassObservation.frame_rename in nn.
 pose proof (m _ F) as ff;rewrite fits_rename in ff.
 pose proof (m _ I) as ii;rewrite at_rename in ii.
 pose proof (m _ W) as ww;cbn [rename_formula] in ww.
 pose proof (m _ J1) as jj;cbn [rename_formula] in jj;unfold last in jj;cbn [rename_term] in jj;rewrite ArithmeticTowerFixedIteration.advance_rename in jj.
 pose proof (m _ L1) as ll;cbn [rename_formula rename_term] in ll.
 pose proof (m _ D1) as dd;rewrite bounded_digit_rename,ArithmeticTowerFixedIteration.advance_rename,ArithmeticTermTowerBounds.iterate_rename in dd.
 pose proof (m _ Jbound) as jb;cbn [rename_formula] in jb;rewrite ArithmeticTowerFixedIteration.advance_rename in jb.
 pose proof (m _ W1) as wb;cbn [rename_formula] in wb;rewrite ArithmeticTermTowerBounds.iterate_rename in wb.
 change (derives K (ArithmeticWorkerBodyParallelProgram.pass (rename_term f (carrier P)) (rename_term f (q 5)) (rename_term f (depth P)) (rename_term f u) v)) in av;rewrite CA in av.
 pose proof (edge K (ren f P) (act f p) (act f q) (rename_term f w) (rename_term f u) v (f_equal (rename_term f) SY) mm nn ww ff av) as paid.
 pose proof (use_round K (ren f P) (rename_term f i) (advance 26 (rename_term f j)) (iterate 26 (rename_term f w)) v ii jb wb vv) as ix.
 unfold point in ix.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ ix jj)
 (ArithmeticCallBounds.forget_successor _ _ _ ll)) dd) vv) paid).
Defined.
End ArithmeticTypedSourceParallelDigitStep.
Print Assumptions ArithmeticTypedSourceParallelDigitStep.next.
