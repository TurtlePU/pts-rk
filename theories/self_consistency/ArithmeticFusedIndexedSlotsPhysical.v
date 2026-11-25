(** Retained slots in the selected weighted physical window initialize the
    frozen replacement worker used under subsequent binders. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax
 ArithmeticWorkerConstructionSetup ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureWindow ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureObserverChoice ArithmeticFusedReentryCarrier
 ArithmeticFusedZeroSelection ArithmeticFusedCapturedNumerics ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedSlotOriginReturn
 ArithmeticFusedPrepaidBudgetScale ArithmeticFusedPrepaidBudgetWindow ArithmeticFusedApplicationRange ArithmeticTypingRowDescent
 ArithmeticFusedIndexedSlotsWindow ArithmeticFusedIndexedSlotsPromotion ArithmeticFusedIndexedSlots.
Module ArithmeticFusedIndexedSlotsPhysical.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module U:=ArithmeticFusedFutureObserverChoice.ArithmeticFusedFutureObserverChoice.
Module R:=ArithmeticFusedReentryCarrier.ArithmeticFusedReentryCarrier.
Module V:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module Z:=ArithmeticFusedCapturedNumerics.ArithmeticFusedCapturedNumerics.
Module T:=ArithmeticTypedModelSyntax.ArithmeticTypedModelSyntax.
Module S0:=ArithmeticFusedPrepaidBudgetScale.ArithmeticFusedPrepaidBudgetScale.
Module X:=ArithmeticFusedIndexedSlots.ArithmeticFusedIndexedSlots.
Module H0:=ArithmeticFusedIndexedSlotsPromotion.ArithmeticFusedIndexedSlotsPromotion.
Module Win:=ArithmeticFusedFutureWindow.ArithmeticFusedFutureWindow.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation H s R0 Nt Wt It:=(T.instance (R.terminal (Z.carrier s)) R0 Nt Wt It).
Local Abbreviation N0:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation cost O e:=(Add (S0.stride O) e).
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation p0 s v e:=(W.Parameters (target s) (target_depth v) e (W.price (worlds s v))).
Definition worker_cover G s:derives G (Le (worker_bound (K s)) (Z.carrier s)).
Proof.
 eapply transitive;[apply (U.in_hi G (worker s) (bound s) (price s));repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|].
 eapply transitive;[apply T.syntax_cover|].
 eapply transitive with (t:=U.input (origin s) (worker s) (width s) (bound s) (price s)).
 - unfold U.input;ArithmeticFusedZeroSelection.pick.
 - apply R.input.
Defined.
Definition models G s v R0 Nt Wt It (mk:derives G (start s v)) (mh:derives G (conditions (H s R0 Nt Wt It))):
 derives G (H0.models (K s) (H s R0 Nt Wt It)).
Proof.
 apply and_intro;[exact (Z.worker_conditions _ _ _ mk)|apply and_intro;[exact mh|]].
 assert (cap:derives G (Le (Z.carrier s) (R.terminal (Z.carrier s)))).
 { eapply transitive with (t:=Add (Z.carrier s) (Z.carrier s));[apply ArithmeticAdditionCancellation.extend_right|].
   unfold R.terminal;ArithmeticFusedZeroSelection.pick. }
 apply and_intro.
 - eapply transitive;[exact (Z.syntax_base G s)|eapply transitive;[exact (Z.base_carrier G s)|eapply transitive;[exact cap|apply T.syntax_cover]]].
 - exact (transitive _ _ _ _ (worker_cover G s) cap).
Defined.
Definition held G O s v w Z0 seed g h P q k C E t B u A R0 Nt Wt It
 (ready:V.ready G s v w Z0) (mh:derives G (conditions (H s R0 Nt Wt It))) (fit:derives G (Le h (remaining v)))
 (cap:derives G (ArithmeticFusedCapturedSlotOriginReturn.point O (K s) (interpretation s) P (ArithmeticFusedCapturedPrefix.target s v)
 (worlds s v) (bound s) (tick v) seed (S0.absolute O (Succ g)) (depth v) (context v) u A q k C E t B)):
 derives G (X.slots O (H s R0 Nt Wt It) (p0 s v h) seed (Add (S0.absolute O g) (N0 O)) k C (depth v) (context v) E).
Proof.
 pose proof (ArithmeticFusedIndexedSlotsWindow.physical G O s v w Z0 seed g h P q k C E t B u A ready fit cap) as low.
 eapply H0.promote;[exact (models G s v R0 Nt Wt It (V.facts ready V.Started) mh)|exact (and_left _ _ _ low)|exact (and_right _ _ _ low)].
Defined.
Definition selected G O s v w Z0 seed g e I P q k C E t B u A R0 Nt Wt It (v':=Win.narrow v (cost O e) I)
 (ready:V.ready G s v w Z0) (mh:derives G (conditions (H s R0 Nt Wt It))) (span:derives G (Le (cost O e) (remaining v)))
 (bi:derives G (Le I (ArithmeticFusedApplicationRange.capacity s))) (table:derives G (Win.point s v (cost O e) I))
 (cap:derives G (ArithmeticFusedCapturedSlotOriginReturn.point O (K s) (interpretation s) P (ArithmeticFusedCapturedPrefix.target s v')
 (worlds s v') (bound s) (tick v') seed (S0.absolute O (Succ g)) (depth v') (context v') u A q k C E t B)):
 derives G (X.slots O (H s R0 Nt Wt It) (p0 s v (Add (N0 O) e)) seed (Add (S0.absolute O g) (N0 O)) k C (depth v) (context v) E).
Proof.
 eapply (held G O s v' w (ArithmeticFusedApplicationRange.box s Z0) seed g (Add (N0 O) e) P q k C E t B u A R0 Nt Wt It);
 [exact (ArithmeticFusedPrepaidBudgetWindow.ready _ _ _ _ _ _ _ ready span bi table)|exact mh| |exact cap].
 apply ArithmeticAdditionOrder.left_monotone,successor_right,reflexive.
Defined.
End ArithmeticFusedIndexedSlotsPhysical.
Print Assumptions ArithmeticFusedIndexedSlotsPhysical.selected.
