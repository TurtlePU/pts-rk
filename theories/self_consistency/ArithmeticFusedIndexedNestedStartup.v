(** Initialize the real remembered frame using the exact stage and environment of the physical contraction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax
 ArithmeticTypingOffsetSetup ArithmeticWorkerConstructionSetup ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext
 ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedNumerics ArithmeticFusedCapturedIndexCall ArithmeticFusedReentryCarrier
 ArithmeticFusedLambdaRankRecovery ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameSyntax ArithmeticFusedFutureWindow
 ArithmeticFusedFramedPhysical ArithmeticFusedFramedRowsDispatch ArithmeticFusedPrepaidRows ArithmeticFusedFramedNormal.
Module ArithmeticFusedIndexedNestedStartup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module P:=ArithmeticFusedCapturedPrefix.ArithmeticFusedCapturedPrefix.
Module M:=ArithmeticFusedLambdaRankRecovery.ArithmeticFusedLambdaRankRecovery.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module Z:=ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Module A:=ArithmeticFusedFramedPhysical.ArithmeticFusedFramedPhysical.
Module D:=ArithmeticFusedFramedRowsDispatch.ArithmeticFusedFramedRowsDispatch.
Local Abbreviation numer:=ArithmeticFusedCapturedNumerics.carrier.
Local Abbreviation IN:=ArithmeticFusedCapturedIndexCall.inputs.
Local Abbreviation pool O s v rs ns sel:=(ArithmeticTypingOffsetSetup.conditions (P.source O s v rs ns sel)).
Local Abbreviation frozen s rt nt wt it:=(ArithmeticTypedModelSyntax.point (ArithmeticFusedReentryCarrier.terminal (numer s)) rt nt wt it).
Local Ltac field a:=first [exact a|exact (and_left _ _ _ a)|let b:=constr:(and_right _ _ _ a) in field b].
Definition frame G O s v P0 q k CT E t T rs ns sel rt nt wt it
 (initial:derives G (IN false Zero O P0 s v q k CT E t T))
 (source_model:derives G (pool O s v rs ns sel)) (terminal_model:derives G (frozen s rt nt wt it)):
 M.frame G (P.phase O s v k CT rs ns sel rt nt wt it) (P.fields s v CT E) k CT.
Proof.
 exact (P.rank_frame_index G O s v k CT t T
  (ltac:(field initial)) (ltac:(field initial)) (ltac:(field initial)) (ltac:(field initial)) (ltac:(field initial))
  (ltac:(field initial)) (ltac:(field initial)) (ltac:(field initial)) (ltac:(field initial))
  rs ns sel source_model rt nt wt it terminal_model P0 E q (ltac:(field initial)) (ltac:(field initial)) (ltac:(field initial))).
Defined.
Definition dispatch G O s v P0 q k CT E t T rs ns sel rt nt wt it g w z PF
 (F0:=P.phase O s v k CT rs ns sel rt nt wt it)
 (pp:=A.parameters O s v (F.terminal F0) g)
 (initial:derives G (IN false Zero O P0 s v q k CT E t T))
 (source_model:derives G (pool O s v rs ns sel)) (terminal_model:derives G (frozen s rt nt wt it))
 (ready:R.ready G s v w z) (grade:derives G (Le g (numer s))):
 D.ready G (ArithmeticFusedPrepaidRows.remembered O PF) (F0,pp).
Proof.
 pose (fr:=frame G O s v P0 q k CT E t T rs ns sel rt nt wt it initial source_model terminal_model).
 constructor;[reflexivity|exact (M.models fr)|exact (ArithmeticFusedFutureWindow.prefix G s v (R.facts ready R.Started))|
 exact (M.models fr Z.source_syntax)| |reflexivity|reflexivity].
 eapply transitive;[exact (M.models fr Z.source_syntax)|eapply and_left;exact (ArithmeticFusedFramedNormal.bounds G s rt nt wt it)].
Defined.
End ArithmeticFusedIndexedNestedStartup.
Print Assumptions ArithmeticFusedIndexedNestedStartup.frame.
Print Assumptions ArithmeticFusedIndexedNestedStartup.dispatch.
