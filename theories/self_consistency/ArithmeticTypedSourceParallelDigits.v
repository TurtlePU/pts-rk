(** Any accepted history, even from a different pass table, stays within its
    funded sequence of tower digits. The theorem includes the final digit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticNumericEnvelopes ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticCheckerFacts
 ArithmeticTypedSourceParallelDigitSyntax ArithmeticTypedSourceParallelDigitStep ArithmeticParallelRoundResources ArithmeticParallelPassBounds ArithmeticParallelPassShared ArithmeticParallelPassData
 ArithmeticParallelPassFunctionality ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticTowerFixedIteration
 ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticAdditionOrder.
Module ArithmeticTypedSourceParallelDigits.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
 ArithmeticTypedSourceParallelDigitSyntax.ArithmeticTypedSourceParallelDigitSyntax ArithmeticTypedSourceParallelDigitStep.ArithmeticTypedSourceParallelDigitStep.
Local Abbreviation ren f:=(maps (rename_term f)).
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Definition zero G P (TD:derives G (digitF (tower P) (base P) (target P) (cap P)))
 (LD:derives G (digitF (digits P) (Succ (carrier P)) (offset P) (value P))):derives G (at_round P Zero).
Proof.
 pose proof (push 3 (domain P) G _ TD) as td;unfold raise in td;rewrite bounded_digit_rename in td.
 pose proof (push 3 (domain P) G _ LD) as ld;unfold raise in ld;rewrite bounded_digit_rename in ld.
 unfold at_round;apply ArithmeticBoundedQuantifierBlocks.introduce;unfold point;do 5 apply imp_intro;eapply (zero_point _ (ren (fun i=>3+i) P) (Var 2) (Var 1) (Var 0));
 [do 5 apply under;exact td|do 5 apply under;exact ld|do 4 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Defined.
Definition successor G P p q h i (SY:syn P=p 2) (CA:carrier P=q 0)
 (M:derives G (ready (maximum P) p)) (N:derives G (frame q)) (S:derives G (segment P h)) (T:derives G (Le (target P) h))
 (H:derives G (rows P q)) (I:derives G (at_round P i)):derives G (at_round P (Succ i)).
Proof.
 pose (f:=fun x=>3+x);pose (V:=domain P).
 pose proof (push 3 V G _ M) as mm;unfold raise in mm;rewrite ArithmeticParallelPassBounds.ready_rename in mm.
 pose proof (push 3 V G _ N) as nn;unfold raise in nn;rewrite ArithmeticParallelPassObservation.frame_rename in nn.
 pose proof (push 3 V G _ S) as ss;unfold raise in ss;rewrite segment_rename in ss.
 pose proof (push 3 V G _ T) as tt;unfold raise in tt;cbn [rename_formula] in tt.
 pose proof (push 3 V G _ H) as hh;unfold raise in hh;rewrite rows_rename in hh.
 pose proof (push 3 V G _ I) as ii;unfold raise in ii;rewrite at_rename in ii.
 unfold at_round;apply ArithmeticBoundedQuantifierBlocks.introduce;unfold point;do 5 apply imp_intro;
 eapply (next _ (ren f P) (act f p) (act f q) (up 3 h) (up 3 i) (Var 2) (Var 1) (Var 0) (f_equal (rename_term f) SY) (f_equal (rename_term f) CA));
 [do 5 apply under;exact mm|do 5 apply under;exact nn|do 5 apply under;exact ss|do 5 apply under;exact tt|do 5 apply under;exact hh|do 5 apply under;exact ii|
 do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Defined.
Definition all_rounds G P p q h (SY:syn P=p 2) (CA:carrier P=q 0)
 (M:derives G (ready (maximum P) p)) (N:derives G (frame q)) (S:derives G (segment P h)) (T:derives G (Le (target P) h))
 (H:derives G (rows P q)) (TD:derives G (digitF (tower P) (base P) (target P) (cap P)))
 (LD:derives G (digitF (digits P) (Succ (carrier P)) (offset P) (value P))):derives G (All (property P)).
Proof.
 apply induct;[apply property_bounded|rewrite property_inst;exact (zero G P TD LD)|].
 pose proof (renaming _ _ Datatypes.S M) as mm;rewrite ArithmeticParallelPassBounds.ready_rename in mm.
 pose proof (renaming _ _ Datatypes.S N) as nn;rewrite ArithmeticParallelPassObservation.frame_rename in nn.
 pose proof (renaming _ _ Datatypes.S S) as ss;rewrite segment_rename in ss.
 pose proof (renaming _ _ Datatypes.S T) as tt;cbn [rename_formula] in tt.
 pose proof (renaming _ _ Datatypes.S H) as hh;rewrite rows_rename in hh.
 rewrite property_next;apply all_intro,imp_intro;eapply (successor _ (ren Datatypes.S P) (act Datatypes.S p) (act Datatypes.S q) (shift_term h) (Var 0)
 (f_equal shift_term SY) (f_equal shift_term CA));[apply under;exact mm|apply under;exact nn|apply under;exact ss|apply under;exact tt|apply under;exact hh|apply here].
Defined.
Theorem digit G p q h M b T n x y l L j w k i z c (R:derives G (ready M p)) (N:derives G (frame q))
 (S:derives G (ArithmeticTowerSyntax.segment h M b T)) (F:derives G (Le (last j i) h))
 (H:derives G (ArithmeticNormalHistorySyntax.history (q 0) (q 5) n x y l L))
 (J:derives G (digitF T b j w)) (D:derives G (digitF T b (last j i) c))
 (X:derives G (Le (Add n x) w)) (U:derives G (ArithmeticParallelPassData.scope M p n x))
 (I:derives G (Eq (Add k i) l)) (Z:derives G (digitF L (Succ (q 0)) k z)):
 derives G (And (Le (Add n z) c) (ArithmeticParallelPassData.scope M p n z)).
Proof.
 pose (P:=Config M (p 2) n L (q 0) (last j i) k z c b T l).
 pose proof (all_elim G _ i (all_rounds G P p q h eq_refl eq_refl R N S F (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ H) D Z)) as A;rewrite property_inst in A.
 assert (JH:derives G (Le j h)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact F]).
 pose proof (transitive _ _ _ _ JH (and_left _ _ _ S)) as jh.
 pose proof (and_left _ _ _ (ArithmeticTowerRowSyntax.node_value _ _ _ _ _ _ (ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ S JH) J)) as wh.
 pose proof (ArithmeticTowerRowSyntax.digit_index _ _ _ _ _ _ (symmetry _ _ _ I) (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ H)) as ld.
 pose proof (use_round G P i j w x A jh wh ld) as B.
 unfold point in B;apply (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ B (eq_reflexivity _ _))
 (left_equality _ _ _ _ (symmetry _ _ _ I) (reflexive _ _))) J) ld) (and_intro _ _ _ X U)).
Qed.
Theorem endpoint G p q h M b T n x y l L j w c (R:derives G (ready M p)) (N:derives G (frame q))
 (S:derives G (ArithmeticTowerSyntax.segment h M b T)) (F:derives G (Le (last j l) h))
 (H:derives G (ArithmeticNormalHistorySyntax.history (q 0) (q 5) n x y l L))
 (J:derives G (digitF T b j w)) (D:derives G (digitF T b (last j l) c))
 (X:derives G (Le (Add n x) w)) (U:derives G (ArithmeticParallelPassData.scope M p n x)):
 derives G (And (Le (Add n y) c) (ArithmeticParallelPassData.scope M p n y)).
Proof. eapply (digit G p q h M b T n x y l L j w Zero l y c R N S F H J D X U);
 [eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionOrder.commutative|apply arithmetic,addition_zero]|eapply ArithmeticNormalHistorySyntax.initial;exact H]. Qed.
End ArithmeticTypedSourceParallelDigits.
Print Assumptions ArithmeticTypedSourceParallelDigits.digit.
Print Assumptions ArithmeticTypedSourceParallelDigits.endpoint.
