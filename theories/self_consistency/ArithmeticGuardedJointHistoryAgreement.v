(** Read the result in the caller's original observer. An independently
    produced auxiliary history begins at the same ordinary substitution;
    greedy lockstep identifies the two endpoints. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSubstitutionCrossModel
 ArithmeticNormalHistorySyntax ArithmeticLambdaWorkerProfile ArithmeticCapturedArgumentEndpoint ArithmeticParallelPassObservation ArithmeticGuardedSubstitutionSweep
 ArithmeticGuardedJointHistorySyntax ArithmeticGuardedJointHistoryFrames ArithmeticGuardedJointHistorySupply ArithmeticGuardedJointHistories ArithmeticGuardedJointHistoryFunding.
Module ArithmeticGuardedJointHistoryAgreement.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticParallelPassObservation.ArithmeticParallelPassObservation
 ArithmeticGuardedJointHistorySyntax.ArithmeticGuardedJointHistorySyntax ArithmeticGuardedJointHistoryFrames.ArithmeticGuardedJointHistoryFrames
 ArithmeticGuardedJointHistorySupply.ArithmeticGuardedJointHistorySupply ArithmeticGuardedJointHistoryFunding.ArithmeticGuardedJointHistoryFunding.
Local Abbreviation rn:=rename_term. Local Abbreviation model:=ArithmeticCheckerFacts.model. Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Theorem observed G N p h M B T q j w o W R t u (v:fixed G N p)(win:window G p h M B T q j w)
 (op:derives G (frame o))(rm:derives G (model W R (Succ W)))(sub:derives G (raw W R (p 17)(p 18)t))(H:derives G (pre (o 0)(o 5)(p 0)t u (p 1))):derives G (Eq u (p 10)).
Proof.
 pose (tracks:=fixed_tracks _ _ _ v).
 pose (req:=at_index G p h M B T q j w (p 1)(p 17)(p 18) tracks win (reflexive _ _)
 (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ (body_rows _ _ _ v))(ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ (arg_rows _ _ _ v))).
 eapply (open_rows G p (p 1)(p 17)(p 18) _ req);intros J f m x z L d.
 pose (v0:=raise _ _ _ _ _ m v);pose (w0:=window_up _ _ _ _ _ _ _ _ _ _ _ m win).
 pose (end0:=result J _ (ren f p) _ _ _ _ _ _ _ _ _ _ _ _ _ v0 w0 d).
 eapply transitivity;[|exact end0].
 pose proof (m _ op) as frame0;rewrite frame_rename in frame0. pose proof (m _ rm) as model0;rewrite ArithmeticCheckerFacts.model_rename in model0.
 pose proof (m _ sub) as orig;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in orig.
 pose proof (m _ H) as path;rewrite ArithmeticLambdaWorkerProfile.prefix_rename in path.
 eapply (ArithmeticCapturedArgumentEndpoint.paired J (ren f o)(observer Subject (ren f p))(rn f (p 0))(rn f t)x(rn f u)z(rn f (p 1)) frame0 (subject_frame _ _ _ v0)).
 - eapply ArithmeticSubstitutionCrossModel.unique;[exact model0|exact (raw_model _ _ _ v0)|exact orig|field d].
 - exact path.
 - eapply ArithmeticLambdaWorkerProfile.prefix_value;field d.
Qed.
End ArithmeticGuardedJointHistoryAgreement.
Print Assumptions ArithmeticGuardedJointHistoryAgreement.observed.
