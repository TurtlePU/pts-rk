(** Instantiate the graded family at the selected physical seed. The root
    frame bounds its own context head. At a binder the actual rank-one
    annotation supplies the declaration's low scope and code price. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetInsertion ArithmeticTypingOffsetCarrier ArithmeticStructuralCallBounds
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureFrameAnchor ArithmeticFusedFutureGuardedLeaves ArithmeticFusedFutureGuardedQuotation
 ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureComputedEntry
 ArithmeticFusedEnvironmentWidth ArithmeticFusedPhysicalPrices ArithmeticFusedFutureWindow
 ArithmeticFusedGradedFunding ArithmeticFusedGradedLookup ArithmeticFusedAnnotationStart
 ArithmeticFusedRankOneReplaceBound ArithmeticFusedGradedFamily ArithmeticFusedResidualResult.
Module ArithmeticFusedGradedFamilyRoot.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module I := ArithmeticFusedFutureFamilyInstance.ArithmeticFusedFutureFamilyInstance.
Module R := ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module L := ArithmeticFusedGradedLookup.ArithmeticFusedGradedLookup.
Module F := ArithmeticFusedGradedFunding.ArithmeticFusedGradedFunding.
Module M := ArithmeticFusedGradedFamily.ArithmeticFusedGradedFamily.
Local Abbreviation sort := (unary StructuralCodes.TSort).
Local Abbreviation ext := (binary StructuralCodes.GExtend).
Local Ltac field H := first [exact H|exact (and_left _ _ _ H)|let p:=constr:(and_right _ _ _ H) in field p].

Definition family s v w Z g := M.Family (I.family s (source_depth v) (target_depth v) w (remaining v) Z) (F.seed s) g.
Section Physical.
Variables (G:list formula) (s:setup) (v:frame) (w Z:term) (ready:R.ready G s v w Z).
Let started:=R.facts ready R.Started.
Let m:=ArithmeticFusedFutureWindow.prefix G s v started.
Let frame0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ started))).
Let prefix:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ frame0))).
Local Abbreviation state g := (L.state (target s) (F.seed s) g).
Definition root : derives G (state Zero (depth v) (context v)).
Proof.
 eapply L.enter;[exact m|eapply L.room_at;[apply zero|exact (F.maximum G s v w Z ready)]| |].
 - eapply ArithmeticModelCarrier.original_fact;[apply ArithmeticTypingOffsetInsertion.scope_target;exact m|
     apply ArithmeticTypingOffsetModels.scope_original;exact m|apply ArithmeticTypingOffsetModels.target_original;exact m|].
   exact (ArithmeticFusedFutureGuardedLeaves.context_scope G s v started).
 - eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   unfold ArithmeticFusedPhysicalPrices.prefix_bound,ArithmeticFusedFutureObserverChoice.context_head.
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
   apply ArithmeticStructuralCallBounds.pair_monotone.
   + eapply left_equality;[apply ArithmeticEquality.symmetry;field prefix|].
     eapply ArithmeticFusedFutureFrameAnchor.depth_bound;[exact frame0|field started].
   + apply ArithmeticStructuralCallBounds.pair_monotone;[|apply reflexive].
     eapply transitive;[field frame0|]. eapply ArithmeticFusedFutureFrameAnchor.data_bound;exact frame0.
Defined.
Definition binder g t rank u V
 (parent:derives G (state g (depth v) (context v)))
 (grade:derives G (Le g (Add (bound s) (duration s))))
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) t (sort rank)))
 (joined:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) t (sort rank) u V)):
 derives G (state (Succ g) (Succ (depth v)) (ext (context v) u)).
Proof.
 eapply L.extend;[exact m|eapply L.room_at;[exact grade|exact (F.maximum G s v w Z ready)]|exact parent| |].
 - eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   eapply transitive;[|exact (ArithmeticFusedPhysicalPrices.allowance_prefix G s v w Z ready)].
   eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
   apply ArithmeticFusedRankOneReplaceBound.bound with (1:=ArithmeticFusedAnnotationStart.input G s v w Z t rank u V ready typed joined).
 - eapply ArithmeticTypingOffsetCarrier.normal_subject;[exact m|].
   exact (ArithmeticFusedFutureGuardedQuotation.low_normal G s v t (sort rank) u V started
     ltac:(field (R.facts ready R.Profile)) joined).
Defined.
Definition collect g (current:derives G (state g (depth v) (context v))):
 derives G (M.state (family s v w Z g) (I.coordinates (physical s) v) (arity v) (domain v)).
Proof.
 apply and_intro;[|exact current].
 exact (I.collect_concrete G s v w Z (R.clock_eq ready) started (R.facts ready R.Retained)
   (R.facts ready R.Profile) (R.facts ready R.Window)).
Defined.
Definition use g t A
 (ih:derives G (M.spec (family s v w Z g) (arity v) (domain v) t A))
 (current:derives G (state g (depth v) (context v)))
 (normal:derives G (M.F.normal (M.frame (family s v w Z g)) (arity v) t)):
 derives G (ArithmeticFusedResidualResult.result (local s v) (ArithmeticFusedFutureGuardedFrame.worlds s v)
   (ArithmeticFusedEnvironmentWidth.limit (bound s)) (F.seed s) g t A).
Proof.
 exact (M.use G (family s v w Z g) (I.coordinates (physical s) v) (arity v) (domain v) t A
   (R.fields ready) ih (collect g current) normal).
Defined.
End Physical.
End ArithmeticFusedGradedFamilyRoot.
Print Assumptions ArithmeticFusedGradedFamilyRoot.root.
Print Assumptions ArithmeticFusedGradedFamilyRoot.binder.
Print Assumptions ArithmeticFusedGradedFamilyRoot.use.
