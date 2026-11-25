(** Specialize the ORIGINAL typing induction at the actual retained binder
    child.  The four worker tables and shifted environment are supplied by
    the existing bounded allocation, and the same fixed observers and
    future-query range are retained. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount ArithmeticFusedEnvironmentWidth
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderReturn ArithmeticFusedFutureTypedBinder
 ArithmeticFusedFutureTypingDepth ArithmeticFusedFutureSourceNormality ArithmeticFusedFutureBinderChoice
 ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice
 ArithmeticFusedFuturePhysicalChild ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedResult
 ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureFamilyActions ArithmeticFusedFutureFamilyInstance
 ArithmeticFusedFutureFamilyBounds.
Module ArithmeticFusedFutureFamilyChild.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Section Child.
Variables (G:list formula) (s:setup) (v:frame) (w Z A Y H0 t U:term) (q:nat->term).
Let P:=ArithmeticFusedFutureFamilyInstance.family s (source_depth v) (target_depth v) w (remaining v) Z.
Let child:=ArithmeticFusedFutureBinderReturn.setup s v q.
Let after:=ArithmeticFusedFutureBinderReturn.frame s v A Y H0 (remaining v) (insertion v).
Let a:=ArithmeticFusedFutureFamilyInstance.coordinates (physical child) after.
Hypotheses
 (hw:width s=ArithmeticFusedFutureLiftedBudget.width w (duration s))
 (hm:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (aligned:tick v=passed v)
 (mo:derives G (conditions (origin s)))
 (fund:derives G (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s)))
 (old:derives G (start s v))
 (profile:derives G (ArithmeticFusedFutureBinderReturn.state s v w))
 (small:derives G (Le (ArithmeticFusedFuturePhysicalChild.source_floor (classifier s)) w))
 (fresh:derives G (conditions (ArithmeticFusedFutureBinderReturn.worker s v q)))
 (joint:derives G (ArithmeticFusedFutureTypedBinder.joint s v A Y q))
 (shift:derives G (ArithmeticFusedFutureTypedBinder.shifted_for true s v A Y q H0))
 (budget:derives G (Le (Add (ArithmeticFusedFutureBinderChoice.source (origin s)) (remaining v)) (duration s)))
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin s) (Succ (arity v)) (binary GExtend (domain v) A) t U))
 (window:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticTypingOffsetReamount.at_amount (target s) (remaining v) (insertion v)))).
Definition resumed:derives G (ArithmeticFusedFutureTypedBinder.resumed_for true s v w A Y q H0 (remaining v) (insertion v)).
Proof.
 pose proof (ArithmeticFusedFutureSourceNormality.original G s v _ _ mo old typed) as source_typing.
 eapply (ArithmeticFusedFutureTypedBinder.resume_for true G s v w A Y q H0 (remaining v) (insertion v) t U).
 - rewrite <-hw;exact fund.
 - rewrite hm,hw;reflexivity.
 - exact old.
 - exact profile.
 - exact small.
 - unfold ArithmeticFusedFutureTypingDepth.aligned;rewrite aligned;apply eq_reflexivity.
 - exact fresh.
 - exact joint.
 - exact shift.
 - exact budget.
 - exact source_typing.
Defined.
Lemma after_aligned:tick after=passed after.
Proof. change (Succ (tick v)=Succ (passed v));rewrite aligned;reflexivity. Qed.
Definition state:derives G (ArithmeticFusedFutureFrameFamily.state P a (arity after) (domain after)).
Proof. eapply (ArithmeticFusedFutureFamilyInstance.collect_concrete G child after w Z after_aligned);
 [field resumed|field resumed|field resumed|exact window]. Defined.
Hypotheses
 (hb:derives G (Le (ArithmeticFusedFutureFamilyBounds.helpers P) Z))
 (db:derives G (Le (ArithmeticFusedFutureFamilyBounds.data P) Z))
 (ib:derives G (Le (duration s) Z))
 (wb:derives G (Le (ArithmeticFusedFutureFamilyBounds.width P) Z))
 (reserve:derives G (Le (ArithmeticFusedFutureTypedBinder.reserve s) Z))
 (tables:forall i,i<4->derives G (Le (q i) (ArithmeticFusedFutureTypedBinder.reserve s)))
 (insertion_bound:derives G (Le (insertion v) Z)).
Definition fields:forall i,i<16->derives G (Le (a i) Z).
Proof.
 eapply (ArithmeticFusedFutureFamilyBounds.fields G P a (arity after) (domain after) state);
 [exact hb|exact db|exact ib|exact wb| | |exact insertion_bound].
 - intros [|[|[|[|i]]]] hi;try lia;
   (eapply transitive;[|exact reserve]);apply tables;lia.
 - eapply transitive;[exact (ArithmeticFusedFutureFamilyBounds.local_data G P a (arity after) (domain after) state)|exact db].
Defined.
Definition run
 (ih:derives G (ArithmeticFusedFutureFrameFamily.spec P (Succ (arity v)) (binary GExtend (domain v) A) t U))
 (nf:derives G (ArithmeticFusedFutureFrameFamily.normal P (Succ (arity v)) t)):
 derives G (ArithmeticFusedFutureGuardedResult.result (local child after) (ArithmeticFusedFutureGuardedFrame.worlds child after)
  (ArithmeticFusedEnvironmentWidth.limit (bound s)) t U).
Proof.
 change (derives G (ArithmeticFusedFutureGuardedResult.result (local child after)
  (ArithmeticFusedFutureGuardedFrame.worlds child after) (ArithmeticFusedEnvironmentWidth.limit (bound child)) t U)).
 rewrite <-(ArithmeticFusedFutureFamilyInstance.concrete_result child after w Z t U).
 exact (ArithmeticFusedFutureFamilyActions.use G P a (arity after) (domain after) t U fields ih state nf).
Defined.
End Child.
End ArithmeticFusedFutureFamilyChild.
Print Assumptions ArithmeticFusedFutureFamilyChild.state.
Print Assumptions ArithmeticFusedFutureFamilyChild.fields.
Print Assumptions ArithmeticFusedFutureFamilyChild.run.
