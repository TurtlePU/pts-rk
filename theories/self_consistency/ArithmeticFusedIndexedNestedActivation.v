(** Evaluate the remembered typing row on the exact two outputs returned by the extended closure. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryProgram ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticTypingOffsetSetup ArithmeticWorkerConstructionSetup ArithmeticTypingRowDescent
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedCompletion
 ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedNumerics ArithmeticFusedReentryCarrier ArithmeticFusedCapturedMemory ArithmeticFusedCapturedIndexCall
 ArithmeticFusedPrepaidBudget ArithmeticFusedPrepaidBudgetScale ArithmeticFusedPrepaidRows ArithmeticFusedGradedLookup
 ArithmeticFusedIndexedSlotsPhysical ArithmeticFusedIndexedSlotsPromotion ArithmeticFusedIndexedWindow ArithmeticFusedIndexedFormationRows
 ArithmeticFusedIndexedSlots ArithmeticFusedIndexedNestedStartup ArithmeticFusedLambdaRankRecovery ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves
 ArithmeticFusedZeroPrefixReady ArithmeticFusedFramedRowsDispatch ArithmeticFusedFramedPhysical ArithmeticFusedFramedFunding ArithmeticFusedFramedPrices
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFramedReprice.
Module ArithmeticFusedIndexedNestedActivation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module A:=ArithmeticFusedIndexedNestedStartup.ArithmeticFusedIndexedNestedStartup.
Module P:=ArithmeticFusedCapturedPrefix.ArithmeticFusedCapturedPrefix.
Module M:=ArithmeticFusedLambdaRankRecovery.ArithmeticFusedLambdaRankRecovery.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module Z:=ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Module B:=ArithmeticFusedFramedPhysical.ArithmeticFusedFramedPhysical.
Module D:=ArithmeticFusedFramedRowsDispatch.ArithmeticFusedFramedRowsDispatch.
Module V:=ArithmeticFusedPrepaidRows.ArithmeticFusedPrepaidRows.
Module X:=ArithmeticFusedIndexedSlots.ArithmeticFusedIndexedSlots.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Local Abbreviation low s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation numer:=ArithmeticFusedCapturedNumerics.carrier.
Local Abbreviation seed0:=ArithmeticFusedFramedFunding.seed. Local Abbreviation grade:=ArithmeticFusedPrepaidBudgetScale.absolute.
Local Abbreviation pr s:=(ArithmeticFusedFramedFunding.price0 (numer s)).
Local Abbreviation N:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation prev s v e:=(W.Parameters (target s) (target_depth v) e (W.price (ArithmeticFusedFutureGuardedFrame.worlds s v))).
Local Ltac field a:=first [exact a|exact (and_left _ _ _ a)|let b:=constr:(and_right _ _ _ a) in field b].
Definition result G O s v P0 q k CT E t T rs ns sel rt nt wt it g w z PF e x Y m clock b r
 (F0:=P.phase O s v k CT rs ns sel rt nt wt it) (p:=B.parameters O s v (F.terminal F0) g)
 (h:=Add (N O) e)
 (ready:R.ready G s v w z) (outer:derives G (Le g (numer s)))
 (initial:derives G (ArithmeticFusedCapturedIndexCall.inputs false Zero O P0 s v q k CT E t T))
 (source_model:derives G (ArithmeticTypingOffsetSetup.conditions (P.source O s v rs ns sel)))
 (terminal_model:derives G (ArithmeticTypedModelSyntax.point (ArithmeticFusedReentryCarrier.terminal (numer s)) rt nt wt it))
 (critical:D.critical G (V.remembered O PF) (F0,p) e)
 (hold:derives G (Le h (remaining v)))
 (cur:derives G (ArithmeticFusedGradedLookup.state (target s) (seed0 s) (grade O g) (depth v) (context v)))
 (slots:derives G (X.slots O (F.terminal F0) (V.world p h) (seed0 s) (Add (grade O g) (N O)) k CT (depth v) (context v) E))
 (ret:derives G (ArithmeticFusedCapturedMemory.answer_point O (low s) (interpretation s) P0 (P.target s v) m q clock k CT (depth v) (context v) E t T b r x Y)):
 derives G (X.result (prev s v e) (seed0 s) (grade O g) (depth v) (context v) x Y).
Proof.
 pose (fr:=A.frame G O s v P0 q k CT E t T rs ns sel rt nt wt it initial source_model terminal_model).
 pose (md:=A.dispatch G O s v P0 q k CT E t T rs ns sel rt nt wt it g w z PF initial source_model terminal_model ready outer).
 pose proof (D.typed _ _ _ e k CT t T md critical (ltac:(field initial))) as row.
 pose (st:=R.facts ready R.Started).
 pose (models:=ArithmeticFusedIndexedSlotsPhysical.models G s v rt nt wt it st (M.models fr Z.terminal_model)).
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ ret))) as out.
 assert (sc:derives G (ArithmeticHereditaryNormalSyntax.normal (F.terminal F0) k t)).
 { eapply (ArithmeticFusedZeroPrefixReady.subject_normal _ F0 k t (M.models fr));field initial. }
 pose proof (ArithmeticFusedFutureGuardedCompletion.ready G s v (R.price_eq ready) (R.bound_eq ready) st) as available.
 assert (fits:derives G (Le h (V.Q.amount (target s)))) by (eapply transitive;[exact hold|field available]).
 assert (observed:derives G (X.result (V.world p e) (V.seed p) (Add (V.initial p) Zero) (depth v) (context v) x Y)).
 { eapply (ArithmeticFusedIndexedFormationRows.observe G F0 p (P.fields s v CT E) k CT t T x Y e Zero h).
   - exact (M.bounded fr).
   - exact (M.current fr).
   - exact row.
   - exact sc.
   - apply zero.
   - eapply right_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply reflexive].
   - exact fits.
   - eapply ArithmeticFusedPrepaidBudget.promote_to;[eapply right_equality;[apply symmetry,arithmetic,addition_zero|apply reflexive]|exact cur].
   - exact slots.
   - eapply (ArithmeticFusedIndexedSlotsPromotion.export G (low s) (F.terminal F0) ArithmeticHereditaryProgram.Replace [Zero;depth v;E;t;x]);[exact models|field out].
   - eapply (ArithmeticFusedIndexedSlotsPromotion.export G (low s) (F.terminal F0) ArithmeticHereditaryProgram.Replace [Zero;depth v;E;T;Y]);[exact models|field out].
   - field out. }
 eapply (ArithmeticFusedFramedReprice.validity G (V.world p e));[exact (ArithmeticFusedFramedPrices.world_room G s v w z (target_depth v) e ready)|].
 eapply ArithmeticFusedIndexedWindow.shrink;[apply reflexive| |exact observed].
 eapply right_equality;[apply symmetry,arithmetic,addition_zero|apply reflexive].
Defined.
End ArithmeticFusedIndexedNestedActivation.
Print Assumptions ArithmeticFusedIndexedNestedActivation.result.
