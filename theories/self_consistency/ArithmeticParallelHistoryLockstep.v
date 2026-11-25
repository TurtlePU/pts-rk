(** Greedy histories of equal length and equal source have equal endpoints
    in any two actual pass observers. The induction follows the stored digits. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFormulaActions ArithmeticOrderDeductions
 ArithmeticParallelPassObservation ArithmeticParallelPassFunctionality ArithmeticRankedHistoryDescent ArithmeticRankedOccurrenceInduction ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant ArithmeticLambdaWorkerProfile ArithmeticWorkerBodyParallelProgram
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticParallelHistoryLockstep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticBoundedDigits.ArithmeticBoundedDigits.
Module R:=ArithmeticRankedOccurrenceInduction.ArithmeticRankedOccurrenceInduction.
Module C:=ArithmeticParallelHistoryInvariantSyntax.ArithmeticParallelHistoryInvariantSyntax.
Local Abbreviation rn:=rename_term.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Definition tracks:R.motive.
Proof.
 refine (R.Motive (fun p i n t l g h=>digitF (p 10)(Succ(p 11)) i t) _ _ _ _).
 - intros;apply digit_bounded.
 - intros p q i n t l g h e;rewrite (e 10),(e 11);reflexivity.
 - intros;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename;reflexivity.
 - intros;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst;reflexivity.
Defined.
Definition slots (p q:nat->term) n L K l u (i:nat):=match i with 0=>p 0|1=>p 5|2=>n|3=>L|4=>l|5=>u|10=>K|11=>q 0|_=>Zero end.
Definition step G (p q:nat->term) n K l (u:term) i x y (P:derives G (frame p)) (Q:derives G (frame q))
 (R0:derives G (ArithmeticNormalHistorySyntax.rows (q 0)(q 5) n K l)) (L:derives G (Le (Succ i) l))
 (D:derives G (digitF K (Succ(q 0)) (Succ i) x)) (F:derives G (actual p n x y)):derives G (digitF K (Succ(q 0)) i y).
Proof.
 pose (cfg:=C.Config (q 0)(q 5) n K l u (C.Pinned u)).
 eapply (ArithmeticParallelHistoryInvariant.open_previous G cfg i x);[exact L|exact R0|exact D|];intros J f m v d h;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename.
 pose proof (m _ P) as pm;rewrite frame_rename in pm;pose proof (m _ Q) as qm;rewrite frame_rename in qm.
 pose proof (m _ F) as ff;unfold actual in ff;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in ff.
 eapply ArithmeticLambdaWorkerProfile.digit_value;[|exact d].
 eapply (ArithmeticParallelPassFunctionality.agree J (ren f q)(ren f p)(rn f n)(rn f x));[exact qm|exact pm|exact h|exact ff].
Qed.
Theorem ends G p q n t s u z l L K (P:derives G (frame p)) (Q:derives G (frame q)) (E:derives G (Eq t s))
 (H:derives G (hist (p 0)(p 5) n t u l L)) (J:derives G (hist (q 0)(q 5) n s z l K)):derives G (Eq u z).
Proof.
 set (v:=slots p q n L K l u).
 assert (local:ArithmeticRankedHistoryDescent.rule G tracks v).
 { intros U f m i x y le dx dy pass same.
   pose proof (m _ P) as pm;rewrite frame_rename in pm;pose proof (m _ Q) as qm;rewrite frame_rename in qm.
   pose proof (m _ (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ J)) as rr;rewrite ArithmeticNormalHistorySyntax.rows_rename in rr.
   eapply (step U (ren f p)(ren f q)(rn f n)(rn f K)(rn f l)(rn f z) i x y pm qm rr le same pass). }
 assert (first:derives G (ArithmeticRankedHistoryDescent.current tracks v l t)).
 { eapply ArithmeticLambdaWorkerProfile.digit_value;[apply symmetry;exact E|exact (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ J)]. }
 pose proof (ArithmeticRankedHistoryDescent.descend G tracks v t local H first) as d.
 eapply ArithmeticNormalHistoryTraversal.digit_unique;[exact d|exact (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ J)].
Qed.
End ArithmeticParallelHistoryLockstep.
Print Assumptions ArithmeticParallelHistoryLockstep.ends.
