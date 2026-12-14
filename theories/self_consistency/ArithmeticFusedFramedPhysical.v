(** Assemble the resources of the remembered induction at its selected
    physical prefix. The source worker and its terminal observer stay fixed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedNumerics ArithmeticFusedZeroSelection
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedCompletion ArithmeticFusedFutureWindow
 ArithmeticFusedLambdaRankRecovery ArithmeticFusedFramedSetup ArithmeticFusedFramedFunding ArithmeticFusedFramedGrade ArithmeticFusedFramedNormal ArithmeticFusedFramedPrices
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedPrepaidRows ArithmeticFusedPrepaidBudgetScale ArithmeticFusedGradedFunding ArithmeticFusedIndexedProductValidity.
Module ArithmeticFusedFramedPhysical.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation x0:=ArithmeticFusedCapturedNumerics.carrier.
Local Abbreviation price0:=ArithmeticFusedFramedFunding.price0.
Local Abbreviation seed0:=ArithmeticFusedFramedFunding.seed.
Local Abbreviation phase:=ArithmeticFusedCapturedPrefix.phase.
Local Abbreviation absolute:=ArithmeticFusedPrepaidBudgetScale.absolute.
Local Abbreviation worker0:=ArithmeticFusedZeroFrameSyntax.terminal.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Definition parameters O s v H g:=ArithmeticFusedPrepaidRows.Parameters H (target s) (target_depth v) (price0 (x0 s)) (seed0 s) (absolute O g).
Definition ready G O s v k C Rs Ns sel Rt Nt Wt It g y V a kc Cc
 (F0:=phase O s v k C Rs Ns sel Rt Nt Wt It)
 (r:ArithmeticFusedFutureFamilyContext.ready G s v y V)
 (frame:ArithmeticFusedLambdaRankRecovery.frame G F0 a kc Cc)
 (old:derives G (Le (ArithmeticFusedZeroSelection.old O) (width s)))
 (outer:derives G (Le g (x0 s))):
 ArithmeticFusedFramedSetup.ready G F0 (parameters O s v (worker0 F0) g).
Proof.
 pose proof (ArithmeticFusedFutureFamilyContext.facts r ArithmeticFusedFutureFamilyContext.Started) as st.
 pose proof (ArithmeticFusedFutureWindow.prefix G s v st) as mq.
 pose proof (ArithmeticFusedFutureGuardedCompletion.ready G s v (ArithmeticFusedFutureFamilyContext.price_eq r)
 (ArithmeticFusedFutureFamilyContext.bound_eq r) st) as starts.
 pose proof (ArithmeticFusedFramedPrices.declaration G s) as cost.
 refine (ArithmeticFusedFramedSetup.Ready G F0 _ (ArithmeticFusedFramedFunding.width0 (x0 s))
 (invoke Scope [price0 (x0 s);price0 (x0 s)]) (ArithmeticFusedLambdaRankRecovery.provider frame) (ArithmeticFusedLambdaRankRecovery.capacity frame)
 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - field starts.
 - exact (ArithmeticFusedFramedNormal.bounds G s Rt Nt Wt It).
 - eapply ArithmeticFusedFramedGrade.paid;[exact mq| |exact outer].
   eapply transitive;[apply ArithmeticFusedCapturedNumerics.normal_old|eapply transitive;[exact old|exact (ArithmeticFusedGradedFunding.width_in G s)]].
 - exact (ArithmeticFusedFramedPrices.world_room G s v y V (target_depth v) Zero r).
 - eapply ArithmeticFusedFramedPrices.base;apply reflexive.
 - apply ArithmeticAdditionCancellation.extend_right.
 - apply ArithmeticDigitBounds.extend_left.
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact (ArithmeticFusedFramedPrices.value G s)].
 - field cost.
 - field cost.
 - field cost.
 - eapply transitive;[|exact (ArithmeticFusedFramedFunding.quotation G s)].
   apply ArithmeticAdditionOrder.right_monotone,ArithmeticDigitBounds.extend_left.
Defined.
End ArithmeticFusedFramedPhysical.
Print Assumptions ArithmeticFusedFramedPhysical.ready.
