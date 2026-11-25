(** The original source typing pays the elapsed time of its frame.
    Consequently any funded source row can choose its full prepaid window
    even if the original observer asked for much less. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticEquality ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFamilySetup ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFrameFamily
 ArithmeticFusedFutureWindow ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureSourceReserve ArithmeticFusedApplicationRange
 ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureTypedBinder ArithmeticFusedSourceRange.
Module ArithmeticFusedOuterWindow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation floor0:=ArithmeticFusedFutureBinderChoice.source.
Local Abbreviation cap:=ArithmeticFusedApplicationRange.capacity.
Local Abbreviation ready:=ArithmeticFusedFutureFamilyContext.ready.
Local Abbreviation configured:=ArithmeticFusedFutureFamilySetup.configured.
Local Abbreviation narrow:=ArithmeticFusedFutureWindow.narrow.
Local Ltac field a:=first [exact a|exact (and_left _ _ _ a)|let c:=constr:(and_right _ _ _ a) in field c].
Definition elapsed G s v t A (st:derives G (start s v))
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin s) (arity v) (domain v) t A)):
 derives G (Le (passed v) (floor0 (origin s))).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))) as frame.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame)))) as prefix.
 eapply transitive with (t:=arity v).
 - eapply right_equality;[apply ArithmeticEquality.symmetry;field prefix|apply ArithmeticDigitBounds.extend_left].
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
 [arity v;domain v;t;A] 0 typed)|apply ArithmeticFusedFutureSourceReserve.normal].
Defined.
Definition choose G s v e t A (st:derives G (start s v))
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin s) (arity v) (domain v) t A))
 (fund:derives G (Le (Add (floor0 (origin s)) e) (duration s))):
 derives G (ArithmeticFusedFutureWindow.result s v e).
Proof. apply ArithmeticFusedFutureWindow.construct;[exact st|].
 eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact (elapsed G s v t A st typed)|exact fund].
Defined.
Definition configure G s k n w cash Z e (M:configured G s k n w cash Z) (within:derives G (Le e cash)):
 configured G s k n w e Z.
Proof.
 pose proof (ArithmeticFusedFutureFamilySetup.evidence M) as ev.
 refine (ArithmeticFusedFutureFamilySetup.Configured G s k n w e Z (ArithmeticFusedFutureFamilySetup.width_eq M)
 (ArithmeticFusedFutureFamilySetup.bound_eq M) (ArithmeticFusedFutureFamilySetup.price_eq M) _).
 unfold ArithmeticFusedFutureFamilySetup.requirements.
 repeat first [solve [field ev]|solve [eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact within|field ev]]|apply and_intro].
Defined.
Definition at_frame G s v w Z e I (r:ready G s v w Z)
 (time:derives G (Le (Add (floor0 (origin s)) e) (duration s)))
 (fit:derives G (Le I Z)) (selected:derives G (ArithmeticFusedFutureWindow.point s v e I)):
 ready G s (narrow v e I) w Z.
Proof.
 refine (ArithmeticFusedFutureFamilyContext.Ready G s (narrow v e I) w Z (ArithmeticFusedFutureFamilyContext.width_eq r)
 (ArithmeticFusedFutureFamilyContext.bound_eq r) (ArithmeticFusedFutureFamilyContext.price_eq r) (ArithmeticFusedFutureFamilyContext.clock_eq r) _ _).
 - intros i;destruct i;try first [exact (ArithmeticFusedFutureFamilyContext.facts r ArithmeticFusedFutureFamilyContext.OriginModel)|
   exact (ArithmeticFusedFutureFamilyContext.facts r ArithmeticFusedFutureFamilyContext.Funding)|exact (and_right _ _ _ selected)|
   exact (ArithmeticFusedFutureFamilyContext.facts r ArithmeticFusedFutureFamilyContext.Retained)|exact (ArithmeticFusedFutureFamilyContext.facts r ArithmeticFusedFutureFamilyContext.SourceFloor)|
   exact (ArithmeticFusedFutureFamilyContext.facts r ArithmeticFusedFutureFamilyContext.Profile)|exact (and_left _ _ _ selected)|
   exact (ArithmeticFusedFutureFamilyContext.facts r ArithmeticFusedFutureFamilyContext.RootWf)|exact time|
   exact (ArithmeticFusedFutureFamilyContext.facts r ArithmeticFusedFutureFamilyContext.Capacities)].
 - intros i hi;destruct (Nat.eq_dec i 15) as [->|neq];[exact fit|].
   replace (ArithmeticFusedFutureFamilyInstance.coordinates (physical s) (narrow v e I) i) with (ArithmeticFusedFutureFamilyInstance.coordinates (physical s) v i).
   + exact (ArithmeticFusedFutureFamilyContext.fields r i hi).
   + destruct i as [|i];[reflexivity|];do 14 (destruct i as [|i];[reflexivity|]);lia.
Defined.
End ArithmeticFusedOuterWindow.
Print Assumptions ArithmeticFusedOuterWindow.choose.
Print Assumptions ArithmeticFusedOuterWindow.at_frame.
