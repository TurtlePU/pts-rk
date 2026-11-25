(** Prepare the weighted source induction at the actual elapsed frame.
    Its single bound includes the whole insertion table domain. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFamilyInstance
 ArithmeticFusedFutureFamilySetup ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureLiftedBudget
 ArithmeticFusedFutureTypedBinder ArithmeticFusedApplicationRange ArithmeticFusedFutureBinderChoice
 ArithmeticFusedZeroSelection ArithmeticFusedMemorySource ArithmeticFusedMemoryDispatch ArithmeticOffsetIdentityBudget.
Module ArithmeticFusedOuterSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation coords:=ArithmeticFusedFutureFamilyInstance.coordinates.
Local Abbreviation ready:=ArithmeticFusedFutureFamilyContext.ready.
Local Abbreviation configured:=ArithmeticFusedFutureFamilySetup.configured.
Local Abbreviation facts:=ArithmeticFusedFutureFamilyContext.facts.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let c:=constr:(and_right _ _ _ H) in field c].
Definition box s v w:=Add (ArithmeticFusedZeroSelection.sum
 [ArithmeticFusedFutureFamilyContext.helpers s;ArithmeticFusedFutureFamilyContext.data s;duration s;
  ArithmeticFusedFutureLiftedBudget.width w (duration s);ArithmeticFusedFutureTypedBinder.reserve s;
  ArithmeticFusedApplicationRange.capacity s]) (ArithmeticFusedZeroSelection.sum (map (coords (physical s) v) (seq 0 16))).
Definition capacities G s v w:derives G (ArithmeticFusedFutureFamilyContext.capacities s w (box s v w)).
Proof. unfold ArithmeticFusedFutureFamilyContext.capacities,box. repeat apply and_intro.
 all: eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];ArithmeticFusedZeroSelection.pick. Defined.
Definition insertion_room G s v w:derives G (Le (ArithmeticFusedApplicationRange.capacity s) (box s v w)).
Proof. unfold box;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];ArithmeticFusedZeroSelection.pick. Defined.
Definition coordinates G s v w i (hi:i<16):derives G (Le (coords (physical s) v i) (box s v w)).
Proof.
 unfold box;eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 apply ArithmeticFusedZeroSelection.component.
 destruct i as [|i];[constructor|];do 15 (destruct i as [|i];[repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|]);lia.
Defined.
Definition common G s v (st:derives G (start s v)):
 derives G (ArithmeticFusedFutureFamilyInstance.common s (source_depth v) (target_depth v)).
Proof. unfold ArithmeticFusedFutureFamilyInstance.common;repeat first [solve [field st]|apply and_intro]. Defined.
Definition at_frame G s v w Z cash (r:ready G s v w Z)
 (time:derives G (Le (Add (ArithmeticFusedFutureBinderChoice.source (origin s)) cash) (duration s))):
 configured G s (source_depth v) (target_depth v) w cash Z.
Proof.
 refine (ArithmeticFusedFutureFamilySetup.Configured _ _ _ _ _ _ _ (ArithmeticFusedFutureFamilyContext.width_eq r)
   (ArithmeticFusedFutureFamilyContext.bound_eq r) (ArithmeticFusedFutureFamilyContext.price_eq r) _).
 unfold ArithmeticFusedFutureFamilySetup.requirements.
 repeat first [exact time|solve [apply common;exact (facts r ArithmeticFusedFutureFamilyContext.Started)]|
   exact (facts r ArithmeticFusedFutureFamilyContext.OriginModel)|exact (facts r ArithmeticFusedFutureFamilyContext.Funding)|
   exact (facts r ArithmeticFusedFutureFamilyContext.SourceFloor)|exact (facts r ArithmeticFusedFutureFamilyContext.RootWf)|
   exact (facts r ArithmeticFusedFutureFamilyContext.Capacities)|apply and_intro].
Defined.
Definition leaves G s k n w cash Z seed O (cfg:configured G s k n w cash Z)
 (mo:derives G (conditions O)) (credit:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s))):
 ArithmeticFusedMemoryDispatch.ready G (ArithmeticFusedFutureFamilyInstance.family s k n w cash Z)
 (ArithmeticFusedMemorySource.Retained seed O).
Proof.
 constructor;[exact (ArithmeticFusedFutureFamilySetup.leaves _ _ _ _ _ _ _ cfg)|exact mo|].
 rewrite (ArithmeticFusedFutureFamilySetup.width_eq cfg) in credit;exact credit.
Defined.
End ArithmeticFusedOuterSetup.
Print Assumptions ArithmeticFusedOuterSetup.coordinates.
Print Assumptions ArithmeticFusedOuterSetup.leaves.
