(** The compact environment pays for its own two witnesses. A single standing
    indexed slot family serves each smaller reach and grade at the same node. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment
 ArithmeticFusedIndexedSlots ArithmeticFusedIndexedSlotsOrigin ArithmeticFusedIndexedWindow ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedPrepaidBudgetScale ArithmeticTypingRowDescent ArithmeticFusedPrepaidRowsLookup ArithmeticFusedCapturedSlotOriginReturn
 ArithmeticFusedClosureEnvironment ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedNumerics ArithmeticWorkerConstructionSetup ArithmeticFusedAtomicAppendBudget.
Module ArithmeticFusedIndexedSlotsWindow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module X:=ArithmeticFusedIndexedSlots.ArithmeticFusedIndexedSlots.
Module J:=ArithmeticJointEnvironment.ArithmeticJointEnvironment.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module S:=ArithmeticFusedPrepaidBudgetScale.ArithmeticFusedPrepaidBudgetScale.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Local Abbreviation rn:=rename_term.
Definition witness G O K N L r k C n D E i A (h:derives G (J.witness O K N L r k C n D E i A)):
 derives G (J.witness O K N (worker_bound K) r k C n D E i A).
Proof.
 eapply (eliminate 2 L);[|exact h];unfold raise;rewrite J.witness_rename.
 match goal with |-derives (?a::?ctx) _=>pose proof (here ctx a) as chosen end.
 pose proof (and_left _ _ _ chosen) as gy;pose proof (and_left _ _ _ (and_right _ _ _ chosen)) as cb.
 eapply (J.witness_intro _ (up_parameters 2 O) (up_parameters 2 K) (up_parameters 2 N) _ _ _ _ _ _ _ _ _ (Var 1) (Var 0));
 [apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [up 2 E;up 2 i;Var 1] 2 gy)|
 apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [up 2 r;up 2 n;up 2 E;up 2 A;Var 0] 4 cb)|
 exact gy|exact cb|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ chosen)))|
 exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ chosen)))].
Defined.
Definition rewidth G O K N L r k C n D E (env:derives G (J.environment O K N L r k C n D E)):
 derives G (J.environment O K N (worker_bound K) r k C n D E).
Proof.
 apply and_intro;[exact (and_left _ _ _ env)|apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ env))|]].
 pose proof (push 2 (syntax_bound O) G _ env) as h;unfold raise in h;rewrite J.environment_rename in h.
 unfold J.entries;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply witness;eapply J.use;[do 2 apply under;exact h|apply under,here|apply here].
Defined.
Definition shrink G O K q r m seed e h g j k C n D E
 (eh:derives G (Le e h)) (gj:derives G (Le g j)) (old:derives G (X.slots O K (W.Parameters q r h m) seed j k C n D E)):
 derives G (X.slots O K (W.Parameters q r e m) seed g k C n D E).
Proof.
 apply X.introduce;intros H f mv i A y B bi lk gy cb.
 pose proof (mv _ old) as o;rewrite X.slots_ren in o.
 eapply ArithmeticFusedIndexedWindow.shrink;[exact (mv _ eh)|exact (mv _ gj)|eapply X.use;[exact o|exact bi|exact lk|exact gy|exact cb]].
Defined.
Local Abbreviation K0 s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation N0:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation q0 s v h:=(W.Parameters (target s) (target_depth v) h (W.price (worlds s v))).
Definition state O s v seed h g k C E:=And
 (J.environment O (K0 s) (interpretation s) (worker_bound (K0 s)) Zero k C (depth v) (context v) E)
 (X.slots O (K0 s) (q0 s v h) seed g k C (depth v) (context v) E).
Definition physical G O s v w Z seed g h P q k C E t B u V (ready:R.ready G s v w Z)
 (standing:derives G (Le h (remaining v)))
 (cap:derives G (ArithmeticFusedCapturedSlotOriginReturn.point O (K0 s) (interpretation s) P (ArithmeticFusedCapturedPrefix.target s v)
 (worlds s v) (bound s) (tick v) seed (S.absolute O (Succ g)) (depth v) (context v) u V q k C E t B)):
 derives G (state O s v seed h (Add (S.absolute O g) (N0 O)) k C E).
Proof.
 pose proof (and_left _ _ _ cap) as origin0.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ origin0))) as charged.
 pose proof (ArithmeticFusedPrepaidRowsLookup.physical_joint G O P s v w Z ready q k C E charged) as joint.
 apply and_intro;[exact (rewidth _ _ _ _ _ _ _ _ _ _ _ joint)|].
 assert (inc:derives G (Le (Add (S.absolute O g) (N0 O)) (S.absolute O (Succ g)))).
 { eapply right_equality;[apply ArithmeticEquality.symmetry,S.strict|apply ArithmeticAdditionOrder.right_monotone,successor_right,reflexive]. }
 eapply shrink;[exact standing|exact inc|].
 eapply ArithmeticFusedIndexedSlotsOrigin.from_universal;[exact (ArithmeticFusedCapturedNumerics.worker_conditions _ _ _ (R.facts ready R.Started))|
 exact joint|exact (and_right _ _ _ cap)].
Defined.
End ArithmeticFusedIndexedSlotsWindow.
Print Assumptions ArithmeticFusedIndexedSlotsWindow.rewidth.
Print Assumptions ArithmeticFusedIndexedSlotsWindow.shrink.
Print Assumptions ArithmeticFusedIndexedSlotsWindow.physical.
