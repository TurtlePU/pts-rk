(** Compare a funded history with an independent history from the same
    term. Reflexivity supplies the initial edge of the checked strip proof. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticParallelRoundResources ArithmeticParallelPassBounds ArithmeticParallelPassData ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax ArithmeticTermTowerBounds ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticSuperdevelopmentFundedHistories ArithmeticNormalReductionInvariant ArithmeticSuperdevelopmentComparisonSupply ArithmeticSuperdevelopmentHistoryBounds ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopment ArithmeticNormalReductionRigidity ArithmeticTypedSourceSuperReplayHeight ArithmeticTypedSourceGreedyReplay ArithmeticSuperdevelopmentSquareAt ArithmeticSuperdevelopmentSubstitutionScope ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticReadbackIndependentHistory.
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
Definition compared G (p q r:nat->term) h M b T n x y l L Y K j w s c N0 Q0 m0 Z0 d0 box W A S H B F
 (R:derives G (ready M p)) (N:derives G (frame q)) (P:derives G (frame r))
 (SG:derives G (seg h M b T)) (Room:derives G (Le (last j l) s)) (SH:derives G (Le s h))
 (Front:derives G (digitF T b j w)) (End:derives G (digitF T b s c)) (Data:derives G (Le (Add n x) w)) (Sc:derives G (scope M p n x))
 (Hist:derives G (hist (q 0) (q 5) n x y l L)) (Other:derives G (hist (r 0) (r 5) n x Y l K))
 (MS:derives G (model A S (Succ A))) (MH:derives G (ArithmeticSuperdevelopment.model W S (Succ A) H))
 (MB:derives G (model B F (Succ B))) (D:derives G (Le (it 26 c) box)) (Raw:derives G (Le (raw box) A))
 (Width:derives G (Le (it 383 box) W)) (Wide:derives G (Le (ArithmeticSuperdevelopmentSubstitutionScope.limit (runs box) A) B))
 (Square:derives G (ArithmeticSuperdevelopmentSquareAt.law W H S (Succ A) F (Succ B) (ArithmeticTypedSourceGreedyReplay.bound box)))
 (NormalModel:derives G (ArithmeticNormalizedFacts.model N0 Q0 m0 Z0 d0))
 (Normal:derives G (ArithmeticNormalReductionInvariant.normal Z0 d0 n y)):derives G (Eq y Y).
Proof.
 pose proof (ArithmeticSuperdevelopmentHistoryBounds.any_digit G p q h M b T n x y l L j w l x s c R N SG Room SH Hist Front End Data Sc (reflexive G l) (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ Hist)) as src.
 pose proof (transitive _ _ _ _ (and_left _ _ _ src) (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 26 G c) D)) as cap.
 pose proof (transitive _ _ _ _ (ArithmeticTypedSourceSuperReplayHeight.graph G box) (transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 299 383 ltac:(lia) G box) Width)) as large.
 pose proof (transitive _ _ _ _ cap (source_region G box)) as region_cap.
 assert (X:derives G (Le x (region box))) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact region_cap]).
 assert (E:derives G (ArithmeticWorkerBodyParallelProgram.pass W H n x x)).
 {eapply ArithmeticSuperdevelopment.refl;[exact MH|eapply transitive;[apply run_room;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact region_cap]|exact X|exact X]|exact large]]. }
 eapply (ArithmeticNormalReductionRigidity.normal_fixed G ArithmeticNormalReductionRigidity.Single W S (Succ A) Zero Zero N0 Q0 m0 Z0 d0 H n y Y NormalModel MH);[|exact Normal].
 exact (ArithmeticSuperdevelopmentFundedHistories.compare G p q r h M b T n x y l L x Y K j w s c box W A S H B F R N P SG Room SH Front End Data Sc Hist Other MS MH MB D Raw Width Wide Square E).
Qed.
Theorem endpoint G (p q r:nat->term) h M b T n x y l L Y K j w s c N0 Q0 m0 Z0 d0
 (R:derives G (ready M p)) (N:derives G (frame q)) (P:derives G (frame r))
 (SG:derives G (seg h M b T)) (Room:derives G (Le (last j l) s)) (SH:derives G (Le s h))
 (Front:derives G (digitF T b j w)) (End:derives G (digitF T b s c)) (Data:derives G (Le (Add n x) w)) (Sc:derives G (scope M p n x))
 (Hist:derives G (hist (q 0) (q 5) n x y l L)) (Other:derives G (hist (r 0) (r 5) n x Y l K))
 (NormalModel:derives G (ArithmeticNormalizedFacts.model N0 Q0 m0 Z0 d0))
 (Normal:derives G (ArithmeticNormalReductionInvariant.normal Z0 d0 n y)):derives G (Eq y Y).
Proof.
 apply (ArithmeticSuperdevelopmentComparisonSupply.supply G (it 26 c));intros I f A S H B F mv ms mh mb raw width wide square.
 rewrite ArithmeticTermTowerBounds.iterate_rename in raw,width,wide,square.
 eapply (compared I (acted f p) (acted f q) (acted f r)
 (rename_term f h) (rename_term f M) (rename_term f b) (rename_term f T) (rename_term f n) (rename_term f x) (rename_term f y)
 (rename_term f l) (rename_term f L) (rename_term f Y) (rename_term f K) (rename_term f j) (rename_term f w) (rename_term f s)
 (rename_term f c) (rename_term f N0) (rename_term f Q0) (rename_term f m0) (rename_term f Z0) (rename_term f d0) (it 26 (rename_term f c)) A A S H B F).
 - moved mv R ready_rename. - moved mv N ArithmeticParallelPassObservation.frame_rename. - moved mv P ArithmeticParallelPassObservation.frame_rename.
 - moved mv SG ArithmeticTowerRowSyntax.segment_rename. - exact (mv _ Room). - exact (mv _ SH).
 - moved mv Front bounded_digit_rename. - moved mv End bounded_digit_rename. - exact (mv _ Data). - moved mv Sc ArithmeticParallelPassData.scope_rename.
 - moved mv Hist ArithmeticNormalHistorySyntax.history_rename. - moved mv Other ArithmeticNormalHistorySyntax.history_rename.
 - exact ms. - exact mh. - exact mb. - apply reflexive. - exact raw. - exact width. - exact wide. - exact square.
 - moved mv NormalModel ArithmeticNormalizedFacts.model_rename.
 - moved mv Normal ArithmeticNormalReductionInvariant.normal_rename.
Qed.
End ArithmeticReadbackIndependentHistory.
Print Assumptions ArithmeticReadbackIndependentHistory.endpoint.
