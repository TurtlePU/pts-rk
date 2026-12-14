(** The physical observer funds the separating insertion using its existing
    re-entry reserve. Only one declaration and one unit of reach are used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticDiscreteOrder ArithmeticEquality ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds
 ArithmeticMultiplicationOrder ArithmeticMultiplicationLaws ArithmeticTermTowerBounds ArithmeticJointWorkerHelpers
 ArithmeticBoundedWorkerLimits ArithmeticCallEnvelope ArithmeticSourceDepthExport ArithmeticInterchangeCarrier
 ArithmeticTreeCodes ArithmeticPairDeductions ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderChoice
 ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureGuardedCompletion ArithmeticFusedFutureGuardedPrefixes ArithmeticFusedFuturePhysicalAssembly
 ArithmeticFusedFutureMapChoice ArithmeticFusedReentryCarrier ArithmeticFusedZeroSelection ArithmeticFusedZeroBinderPrice
 ArithmeticTypingOffsetParameters ArithmeticFusedCapturedReturnFrame ArithmeticFusedCapturedOversize.
Module ArithmeticFusedCapturedRestartContext.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation data s := (ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s)).
Local Abbreviation world := ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation size := ArithmeticFusedCapturedOversize.size.
Local Abbreviation one := (Succ Zero).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h) in field v].
Local Abbreviation ht := ArithmeticTermTowerBounds.height.
Local Lemma add_left k t u : k <= ht t -> S (S k) <= ht (Add t u).
Proof. cbn [ht];intros h;do 2 apply le_n_S;eapply Nat.le_trans;[exact h|apply Nat.le_max_l]. Qed.
Local Lemma add_right k t u : k <= ht u -> S (S k) <= ht (Add t u).
Proof. cbn [ht];intros h;do 2 apply le_n_S;eapply Nat.le_trans;[exact h|apply Nat.le_max_r]. Qed.
Local Lemma head_height t : ht t <= ht (ArithmeticInterchangeCarrier.limit t).
Proof.
 unfold ArithmeticInterchangeCarrier.limit,ArithmeticCheckerProgram.invoke,ArithmeticCheckerProgram.tuple_term,
 ArithmeticTreeCodes.pair_term;cbn [ht].
 let rec branch u := first [apply Nat.le_refl|lazymatch goal with
 | |- _ <= S _ => apply le_S;branch tt
 | |- _ <= Nat.max _ _ => first [eapply Nat.le_trans;[|apply Nat.le_max_l];branch tt|
                                  eapply Nat.le_trans;[|apply Nat.le_max_r];branch tt] end] in branch tt.
Qed.
(** Follow one summand through the existing helper allowance. Evaluating the
    height of the full duplicated syntax tree is unnecessary. *)
Lemma fits : ht (size (Var 0)) <= ArithmeticJointWorkerHelpers.height.
Proof.
 eapply Nat.le_trans with (m:=120);[change (115<=120);lia|].
 unfold ArithmeticJointWorkerHelpers.height,ArithmeticJointWorkerHelpers.allowance;apply add_left.
 unfold ArithmeticBoundedWorkerLimits.completion_limit;apply add_right,add_right,add_left.
 eapply Nat.le_trans;[|apply head_height].
 unfold ArithmeticBoundedWorkerLimits.data_worker;apply add_right,add_right,add_left.
 change (106<=106);apply Nat.le_refl.
Qed.
Definition budget G s (run:derives G (Le one (duration s))):
 derives G (Le (size (data s)) (ArithmeticTypingOffsetParameters.src_bound (target s))).
Proof.
 pose (D:=data s).
 pose (I:=ArithmeticFusedFutureObserverChoice.input (origin s) (worker s) (width s) (bound s) (price s)).
 pose (r:=ArithmeticFusedReentryCarrier.numerics (origin s) (worker s) (duration s) D I).
 pose (tower:=ArithmeticTermTowerBounds.iterate ArithmeticJointWorkerHelpers.height D).
 assert (p:derives G (Le (size D) tower)).
 { eapply transitive;[eapply ArithmeticFusedZeroBinderPrice.one;[exact ArithmeticFusedCapturedOversize.size_sub|
    reflexivity|apply reflexive]|apply ArithmeticTermTowerBounds.height_monotone;exact fits]. }
 assert (step:derives G (Le tower (Mul tower (duration s)))).
 { eapply left_equality;[apply ArithmeticMultiplicationLaws.one_right|apply ArithmeticMultiplicationOrder.right_monotone;exact run]. }
 assert (credit:derives G (Le tower r)).
 { unfold r,ArithmeticFusedReentryCarrier.numerics;eapply transitive;[exact step|].
   eapply transitive;[apply ArithmeticDigitBounds.extend_left|].
   ArithmeticFusedZeroSelection.pick. }
 assert (covered:derives G (Le r (ArithmeticFusedReentryCarrier.target r))).
 { eapply transitive;[exact (ArithmeticCallBounds.field 0 [r;r] G)|].
   eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|].
   unfold ArithmeticFusedReentryCarrier.target,ArithmeticNormalizedProgram.query,ArithmeticCheckerProgram.invoke;ArithmeticFusedZeroSelection.pick. }
 eapply transitive;[exact p|eapply transitive;[exact credit|eapply transitive;[exact covered|apply ArithmeticFusedFutureObserverChoice.reentry_input]]].
Defined.
Definition counterexample G s v
 (priced:price s=ArithmeticFusedFuturePhysicalAssembly.credit_limit (bound s))
 (visible:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (started:derives G (start s v))
 (empty_root:derives G (Le (target_depth v) Zero))
 (available:derives G (Le one (remaining v))):
 derives G (ArithmeticFusedCapturedOversize.separation (world s v) (data s)).
Proof.
 pose proof (ArithmeticFusedFutureGuardedCompletion.ready G s v priced visible started) as r.
 assert (live:derives G (Le one (duration s))).
 { eapply transitive;[exact available|eapply transitive;[apply ArithmeticDigitBounds.extend_left|field started]]. }
 eapply ArithmeticFusedCapturedOversize.exists_world;[field r|eapply transitive;[exact available|field r]|
  exact empty_root|exact available|field r|exact (budget _ _ live)].
Defined.
Definition excludes_start G s v next I a
 (witness:derives G (ArithmeticFusedCapturedOversize.point (world s v) (data s) I a))
 (started:derives G (start s next)):
 derives G (Not (Eq (context next) (ArithmeticCheckerProgram.binary StructuralCodes.GExtend
 (ArithmeticFusedCapturedOversize.destination a) (ArithmeticCheckerProgram.unary StructuralCodes.TSort (ArithmeticCheckerProgram.nc 0))))).
Proof.
 apply imp_intro;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply transitive;[apply under;exact (and_right _ _ _ witness)|
 eapply ArithmeticFusedCapturedReturnFrame.needs_context;[apply under;exact started|apply here]].
Defined.
End ArithmeticFusedCapturedRestartContext.
Print Assumptions ArithmeticFusedCapturedRestartContext.counterexample.
Print Assumptions ArithmeticFusedCapturedRestartContext.excludes_start.
