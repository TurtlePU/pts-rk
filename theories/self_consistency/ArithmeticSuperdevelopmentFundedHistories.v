(** Compare every adjacent pair of actual greedy rows using one fixed box.
    Its reserve is paid once after the last possible history digit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFormulaActions ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticParallelRoundResources ArithmeticParallelPassBounds ArithmeticParallelPassData ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax ArithmeticWorkerBodyParallelProgram ArithmeticTermTowerBounds ArithmeticSuperdevelopment ArithmeticSuperdevelopmentSquareAt ArithmeticSuperdevelopmentSubstitutionScope ArithmeticTypedSourceGreedyReplay ArithmeticTypedSourceSuperMonotonicity ArithmeticSuperdevelopmentHistorySyntax ArithmeticSuperdevelopmentHistories ArithmeticSuperdevelopmentHistoryBounds ArithmeticNormalReductionRigidity ArithmeticNormalReductionInvariant ArithmeticWeakSuperdevelopment ArithmeticWeakSuperdevelopmentReplay ArithmeticTypedSourceSuperReplayHeight ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticContextualBetaRules.
Module ArithmeticSuperdevelopmentFundedHistories.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticParallelPassBounds.ArithmeticParallelPassBounds ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation super:=ArithmeticSuperdevelopment.model.
Local Abbreviation model:=ArithmeticCheckerFacts.model.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation law:=ArithmeticSuperdevelopmentSquareAt.law.
Local Abbreviation size:=ArithmeticTypedSourceGreedyReplay.bound.
Local Abbreviation limit:=ArithmeticSuperdevelopmentSubstitutionScope.limit.
Local Abbreviation scope:=ArithmeticParallelPassData.scope.
Local Abbreviation seg:=ArithmeticTowerSyntax.segment.
Definition pair (q r:nat->term) n l L K y Y W H (i:nat):term:=match i with
 |0=>q 0|1=>q 5|2=>r 0|3=>r 5|4=>n|5=>l|6=>L|7=>K|8=>y|9=>Y|10=>W|_=>H end.
Section History.
Context (G:list formula) (p q r:nat->term) (h M b T n x y l L a Y K j w s c box W A S H B F:term).
Context (R:derives G (ready M p)) (N:derives G (frame q)) (P:derives G (frame r))
 (SG:derives G (seg h M b T)) (Room:derives G (Le (last j l) s)) (SH:derives G (Le s h))
 (Front:derives G (digitF T b j w)) (End:derives G (digitF T b s c)) (Data:derives G (Le (Add n x) w)) (Sc:derives G (scope M p n x))
 (Hist:derives G (hist (q 0) (q 5) n x y l L)) (Other:derives G (hist (r 0) (r 5) n a Y l K))
 (MS:derives G (model A S (Succ A))) (MH:derives G (super W S (Succ A) H)) (MB:derives G (model B F (Succ B)))
 (D:derives G (Le (it 26 c) box)) (Raw:derives G (Le (raw box) A)) (Width:derives G (Le (it 383 box) W))
 (Wide:derives G (Le (limit (runs box) A) B)) (Sq:derives G (law W H S (Succ A) F (Succ B) (size box))).
Local Ltac moved mv hh lem:=let z:=fresh in pose proof (mv _ hh) as z;rewrite lem in z;exact z.
Theorem compare (Edge:derives G (pass W H n x a)):derives G (pass W H n y Y).
Proof.
 eapply (ArithmeticSuperdevelopmentHistories.transport G (pair q r n l L K y Y W H) x a);[|exact Hist|exact Other|exact Edge].
 intros V f mv i t u t1 u1 il dx dy edge f1 f2.
 pose proof (mv _ R) as rr;rewrite ready_rename in rr.
 pose proof (mv _ N) as nn;rewrite ArithmeticParallelPassObservation.frame_rename in nn.
 pose proof (mv _ P) as pp;rewrite ArithmeticParallelPassObservation.frame_rename in pp.
 pose proof (mv _ MS) as ms;rewrite ArithmeticCheckerFacts.model_rename in ms.
 pose proof (mv _ MH) as mh;rewrite ArithmeticSuperdevelopment.model_rename in mh.
 pose proof (mv _ MB) as mb;rewrite ArithmeticCheckerFacts.model_rename in mb.
 assert (data:derives V (And (Le (Add (rename_term f n) t) (rename_term f c)) (scope (rename_term f M) (acted f p) (rename_term f n) t))).
 {eapply (ArithmeticSuperdevelopmentHistoryBounds.any_digit V (acted f p) (acted f q) (rename_term f h) (rename_term f M) (rename_term f b) (rename_term f T) (rename_term f n) (rename_term f x) (rename_term f y) (rename_term f l) (rename_term f L) (rename_term f j) (rename_term f w) (Succ i) t (rename_term f s) (rename_term f c));[exact rr|exact nn|moved mv SG ArithmeticTowerRowSyntax.segment_rename|exact (mv _ Room)|exact (mv _ SH)|moved mv Hist ArithmeticNormalHistorySyntax.history_rename|moved mv Front bounded_digit_rename|moved mv End bounded_digit_rename|exact (mv _ Data)|moved mv Sc ArithmeticParallelPassData.scope_rename|exact il|exact dx]. }
 eapply (ArithmeticTypedSourceSuperMonotonicity.monotone V (rename_term f c) (rename_term f box) (acted f q) (acted f r)
 (rename_term f W) (rename_term f A) (rename_term f S) (rename_term f H) (rename_term f W) (rename_term f A) (rename_term f S) (rename_term f H)
 (rename_term f B) (rename_term f F) (scopes (rename_term f M)) (acted f p 2) (rename_term f n) t u t1 u1).
 - exact ms. - exact mh. - exact ms. - exact mh. - exact mb. - exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rr))).
 - exact nn. - exact pp. - exact (and_left _ _ _ data).
 - pose proof (mv _ D) as d;cbn [rename_formula] in d;rewrite ArithmeticTermTowerBounds.iterate_rename in d;exact d.
 - pose proof (mv _ Raw) as d;cbn [rename_formula] in d;rewrite raw_rename in d;exact d.
 - pose proof (mv _ Width) as d;cbn [rename_formula] in d;rewrite ArithmeticTermTowerBounds.iterate_rename in d;exact d.
 - pose proof (mv _ Wide) as d;cbn [rename_formula] in d;rewrite ArithmeticSuperdevelopmentSubstitutionScope.limit_rename,runs_rename in d;exact d.
 - pose proof (mv _ Sq) as d;rewrite ArithmeticSuperdevelopmentSquareAt.law_rename in d;unfold size in d;cbn [rename_term] in d;rewrite runs_rename,forms_rename in d;exact d.
 - exact (and_right _ _ _ data). - exact edge. - apply or_right;exact f1. - apply or_right;exact f2.
Qed.
Theorem weak_endpoint U T0 cert N0 R0 m0 Z0 d0
 (WeakModel:derives G (ArithmeticNormalizedFacts.model U S (Succ A) T0 (Succ U)))
 (Fits:derives G (Le (ArithmeticContextualBetaRules.budget U) W))
 (Weak:derives G (ArithmeticCheckerFacts.fact T0 (Succ U) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;x;cert;a]))
 (NormalModel:derives G (ArithmeticNormalizedFacts.model N0 R0 m0 Z0 d0))
 (Normal:derives G (ArithmeticNormalReductionInvariant.normal Z0 d0 n y)):derives G (Eq y Y).
Proof.
 pose proof (ArithmeticWeakSuperdevelopment.read G U W S (Succ A) T0 H n x cert a MH Fits WeakModel Weak) as e.
 exact (ArithmeticNormalReductionRigidity.normal_fixed G ArithmeticNormalReductionRigidity.Single W S (Succ A) Zero Zero N0 R0 m0 Z0 d0 H n y Y NormalModel MH (compare e) Normal).
Qed.
Theorem independent_weak_endpoint U C0 R0 T0 cert N0 Q0 m0 Z0 d0
 (External:derives G (model C0 R0 (Succ C0))) (WeakModel:derives G (ArithmeticNormalizedFacts.model U R0 (Succ C0) T0 (Succ U)))
 (Weak:derives G (ArithmeticCheckerFacts.fact T0 (Succ U) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;x;cert;a]))
 (NormalModel:derives G (ArithmeticNormalizedFacts.model N0 Q0 m0 Z0 d0))
 (Normal:derives G (ArithmeticNormalReductionInvariant.normal Z0 d0 n y)):derives G (Eq y Y).
Proof.
 pose proof (ArithmeticSuperdevelopmentHistoryBounds.any_digit G p q h M b T n x y l L j w l x s c R N SG Room SH Hist Front End Data Sc (reflexive G l) (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ Hist)) as src.
 pose proof (transitive _ _ _ _ (and_left _ _ _ src) (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 26 G c) D)) as cap.
 pose proof (transitive _ _ _ _ (ArithmeticTypedSourceSuperReplayHeight.graph G box) (transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 299 383 ltac:(lia) G box) Width)) as large.
 pose proof (ArithmeticWeakSuperdevelopmentReplay.read G U C0 R0 T0 W A S H (scopes M) (p 2) box n x cert a External WeakModel MS MH large Raw (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ R))) cap Sc Weak) as e.
 exact (ArithmeticNormalReductionRigidity.normal_fixed G ArithmeticNormalReductionRigidity.Single W S (Succ A) Zero Zero N0 Q0 m0 Z0 d0 H n y Y NormalModel MH (compare e) Normal).
Qed.
End History.
End ArithmeticSuperdevelopmentFundedHistories.
Print Assumptions ArithmeticSuperdevelopmentFundedHistories.compare.
Print Assumptions ArithmeticSuperdevelopmentFundedHistories.weak_endpoint.
Print Assumptions ArithmeticSuperdevelopmentFundedHistories.independent_weak_endpoint.
