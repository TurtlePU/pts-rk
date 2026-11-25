(** Ordinary terminal queries can exceed even the funded lookup grade.
    The inserted universe is chosen after the graded capacity is known. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticTermTowerBounds ArithmeticFusedBinderAllowance ArithmeticFusedGradedFunding
 ArithmeticFusedGradedLookup ArithmeticFusedFutureFamilyContext ArithmeticFusedCapturedNumerics ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureGuardedCompletion ArithmeticFusedFutureGuardedFrame ArithmeticFusedCapturedOversize
 ArithmeticFusedFutureBinderChoice ArithmeticFusedReentryCarrier ArithmeticFusedEnvironmentWidth ArithmeticFusedPrepaidBudgetScale ArithmeticFusedMemoryHorizon ArithmeticTypingRowDescent ArithmeticTypingOffsetParameters.
Module ArithmeticFusedPrepaidTerminalGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module F:=ArithmeticFusedGradedFunding.ArithmeticFusedGradedFunding.
Module A:=ArithmeticFusedBinderAllowance.ArithmeticFusedBinderAllowance.
Module O:=ArithmeticFusedCapturedOversize.ArithmeticFusedCapturedOversize.
Module L:=ArithmeticFusedGradedLookup.ArithmeticFusedGradedLookup.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Local Abbreviation X:=ArithmeticFusedCapturedNumerics.carrier.
Local Abbreviation num:=ArithmeticFusedReentryCarrier.ArithmeticFusedReentryCarrier.data.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation one:=(Succ Zero).
Local Ltac field h:=first[exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
Definition ceiling s:=Add (X s) (duration s).
Definition threshold s:=A.cap (F.seed s) (ceiling s).
Definition cost w d h b x:=O.size (A.cap (F.context_seed w h d b) (Add x h)).
Lemma cost_sub w d h b x f:subst_term f (cost w d h b x)=cost (subst_term f w) (subst_term f d)
 (subst_term f h) (subst_term f b) (subst_term f x).
Proof. unfold cost;rewrite O.size_sub,A.cap_sub,F.context_seed_sub;reflexivity. Qed.
Lemma cost_height:ArithmeticTermTowerBounds.height (cost (Var 0) (Var 1) (Var 2) (Var 3) (Var 4))<=1706.
Proof. vm_compute;lia. Qed.
Definition budget G s v w Z (ready:R.ready G s v w Z):derives G (Le (O.size (threshold s))
 (ArithmeticTypingOffsetParameters.src_bound (target s))).
Proof.
 pose (dat:=ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s)).
 pose (f:=fun i=>match i with 0=>width s|1=>dat|2=>duration s|3=>ArithmeticFusedEnvironmentWidth.limit (bound s)|_=>X s end).
 assert (fits:forall i,derives G (Le (f i) (X s))).
 { intros [|[|[|[|i]]]];[exact (F.width_in G s)|exact (num G _ _ _ _ _)|
    exact (ArithmeticFusedReentryCarrier.depth G _ _ _ _ _)|exact (F.small_in G s v w Z ready)|apply reflexive]. }
 pose proof (ArithmeticTermTowerBounds.expression_bound (cost (Var 0) (Var 1) (Var 2) (Var 3) (Var 4)) G f (X s) fits) as h.
 rewrite cost_sub in h;eapply transitive;[exact h|].
 eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone,cost_height|exact (F.source_credit G s)].
Defined.
Definition terminal G s v w Z (ready:R.ready G s v w Z) (root0:derives G (Le (target_depth v) Zero))
 (span:derives G (Le one (remaining v))):derives G (O.separation (worlds s v) (threshold s)).
Proof.
 pose proof (ArithmeticFusedFutureGuardedCompletion.ready G s v (R.price_eq ready) (R.bound_eq ready) (R.facts ready R.Started)) as old.
 eapply O.exists_world;[field old|eapply transitive;[exact span|field old]|exact root0|exact span|field old|exact (budget G s v w Z ready)].
Defined.
Definition destination a:=binary GExtend (O.destination a) (unary TSort (nc 0)).
Definition excludes_lookup G s v I a n g (le:derives G (Le g (ceiling s)))
 (selected:derives G (O.point (worlds s v) (threshold s) I a)):
 derives G (Not (L.state (target s) (F.seed s) g n (destination a))).
Proof.
 apply imp_intro;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply transitive;[apply under;exact (and_right _ _ _ selected)|].
 eapply transitive;[exact (ArithmeticCallBounds.call_field _ Context [n;destination a] 1)|].
 eapply transitive;[apply A.head_bound;eapply and_left;apply here|apply A.cap_monotone,under;exact le].
Defined.
Definition weighted G O s v e h I a n (chosen:duration s=ArithmeticFusedMemoryHorizon.horizon (origin s) O e)
 (admitted:derives G (Le h (ArithmeticTypingRowDescent.carrier (origin s))))
 (witness:derives G (O.point (worlds s v) (threshold s) I a)):
 derives G (Not (L.state (target s) (F.seed s) (ArithmeticFusedPrepaidBudgetScale.absolute O h) n (destination a))).
Proof.
 eapply excludes_lookup;[|exact witness]. unfold ceiling;rewrite chosen.
 eapply transitive;[exact (ArithmeticFusedPrepaidBudgetScale.funded G (origin s) O e h admitted)|apply ArithmeticDigitBounds.extend_left].
Defined.
End ArithmeticFusedPrepaidTerminalGrade.
Print Assumptions ArithmeticFusedPrepaidTerminalGrade.terminal.
Print Assumptions ArithmeticFusedPrepaidTerminalGrade.weighted.
