(** An observed weak step commutes with all funded greedy rounds. If their
    first endpoint is normal the second endpoint is identical, even for a
    weak-step certificate in an independently chosen original checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticParallelRoundResources ArithmeticParallelPassBounds ArithmeticParallelPassData ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax ArithmeticTermTowerBounds ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticSuperdevelopmentFundedHistories ArithmeticNormalReductionInvariant ArithmeticSuperdevelopmentComparisonSupply.
Module ArithmeticSuperdevelopmentWeakEndpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticParallelPassBounds.ArithmeticParallelPassBounds ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation scope:=ArithmeticParallelPassData.scope.
Local Abbreviation seg:=ArithmeticTowerSyntax.segment.
Local Abbreviation model:=ArithmeticCheckerFacts.model.
Local Ltac moved mv hh lem:=let z:=fresh in pose proof (mv _ hh) as z;rewrite lem in z;exact z.
Local Opaque ArithmeticTermTowerBounds.iterate.
Theorem endpoint G (p q r:nat->term) h M b T n x y l L a Y K j w s c U C0 R0 T0 cert N0 Q0 m0 Z0 d0
 (R:derives G (ready M p)) (N:derives G (frame q)) (P:derives G (frame r))
 (SG:derives G (seg h M b T)) (Room:derives G (Le (last j l) s)) (SH:derives G (Le s h))
 (Front:derives G (digitF T b j w)) (End:derives G (digitF T b s c)) (Data:derives G (Le (Add n x) w)) (Sc:derives G (scope M p n x))
 (Hist:derives G (hist (q 0) (q 5) n x y l L)) (Other:derives G (hist (r 0) (r 5) n a Y l K))
 (External:derives G (model C0 R0 (Succ C0))) (WeakModel:derives G (ArithmeticNormalizedFacts.model U R0 (Succ C0) T0 (Succ U)))
 (Weak:derives G (ArithmeticCheckerFacts.fact T0 (Succ U) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;x;cert;a]))
 (NormalModel:derives G (ArithmeticNormalizedFacts.model N0 Q0 m0 Z0 d0))
 (Normal:derives G (ArithmeticNormalReductionInvariant.normal Z0 d0 n y)):derives G (Eq y Y).
Proof.
 apply (ArithmeticSuperdevelopmentComparisonSupply.supply G (it 26 c));intros I f A S H B F mv ms mh mb raw width wide square.
 rewrite ArithmeticTermTowerBounds.iterate_rename in raw,width,wide,square.
 eapply (ArithmeticSuperdevelopmentFundedHistories.independent_weak_endpoint I (acted f p) (acted f q) (acted f r)
 (rename_term f h) (rename_term f M) (rename_term f b) (rename_term f T) (rename_term f n) (rename_term f x) (rename_term f y)
 (rename_term f l) (rename_term f L) (rename_term f a) (rename_term f Y) (rename_term f K) (rename_term f j) (rename_term f w) (rename_term f s)
 (rename_term f c) (it 26 (rename_term f c)) A A S H B F).
 - moved mv R ready_rename. - moved mv N ArithmeticParallelPassObservation.frame_rename. - moved mv P ArithmeticParallelPassObservation.frame_rename.
 - moved mv SG ArithmeticTowerRowSyntax.segment_rename. - exact (mv _ Room). - exact (mv _ SH).
 - moved mv Front bounded_digit_rename. - moved mv End bounded_digit_rename. - exact (mv _ Data). - moved mv Sc ArithmeticParallelPassData.scope_rename.
 - moved mv Hist ArithmeticNormalHistorySyntax.history_rename. - moved mv Other ArithmeticNormalHistorySyntax.history_rename.
 - exact ms. - exact mh. - exact mb. - apply reflexive. - exact raw. - exact width. - exact wide. - exact square.
 - moved mv External ArithmeticCheckerFacts.model_rename.
 - moved mv WeakModel ArithmeticNormalizedFacts.model_rename.
 - moved mv Weak ArithmeticCheckerFacts.fact_rename.
 - moved mv NormalModel ArithmeticNormalizedFacts.model_rename.
 - moved mv Normal ArithmeticNormalReductionInvariant.normal_rename.
Qed.
End ArithmeticSuperdevelopmentWeakEndpoint.
Print Assumptions ArithmeticSuperdevelopmentWeakEndpoint.endpoint.
