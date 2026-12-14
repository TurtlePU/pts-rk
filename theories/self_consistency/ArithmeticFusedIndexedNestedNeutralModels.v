(** Recover the actual physical binder's shift in the compact worker and fund
    both original syntax and compact environment evidence in one frozen model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticTypedModelSyntax ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRelativeModelCarrier ArithmeticTypedDestinationCarriers ArithmeticWorkerConstructionSetup
 ArithmeticSupportedLiftResult ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureBinderReturn
 ArithmeticFusedFutureTypedBinder ArithmeticFusedFuturePhysicalShift ArithmeticFusedFuturePhysicalChild ArithmeticFusedFutureLiftedReplay
 ArithmeticFusedFutureSourceReserve ArithmeticFusedFutureSourceNormality ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureBinderChoice
 ArithmeticFusedZeroSelection ArithmeticFusedReentryCarrier ArithmeticFusedCapturedNumerics ArithmeticFusedIndexedSlotsPhysical
 ArithmeticFusedIndexedSlotsPromotion ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticScopeCarrier.
Module ArithmeticFusedIndexedNestedNeutralModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module R:=ArithmeticFusedReentryCarrier.ArithmeticFusedReentryCarrier.
Module S:=ArithmeticFusedFutureSourceReserve.ArithmeticFusedFutureSourceReserve.
Module N:=ArithmeticFusedCapturedNumerics.ArithmeticFusedCapturedNumerics.
Module T:=ArithmeticTypedModelSyntax.ArithmeticTypedModelSyntax.
Module L:=ArithmeticFusedFutureLiftedReplay.ArithmeticFusedFutureLiftedReplay.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation frozen s rt nt wt it:=(T.instance (R.terminal (N.carrier s)) rt nt wt it).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let o:=constr:(and_right _ _ _ h) in field o].
Section Models.
Context (G:list formula) (s:setup) (v:frame) (w z:term) (ready:C.ready G s v w z).
Let st:=C.facts ready C.Started.
Definition compact_lift A X Y (a:nat->term)
 (fresh:derives G (conditions (ArithmeticFusedFutureBinderReturn.worker s v a)))
 (moved:derives G (ArithmeticFusedFutureTypedBinder.shifted_for true s v A X a Y)):
 derives G (L.lifted (K s) (depth v) (arity v) (env v) Y).
Proof.
 assert (inp:derives G (L.input (classifier s) (physical s) (K s) (bound s) (arity v) (domain v) (depth v) (env v))) by (field st).
 eapply (ArithmeticFusedFuturePhysicalShift.observed G (classifier s) (maps s) (worker s) (physical s) w (duration s)
  (passed v) (depth v) (arity v) (env v) (domain v) Y (clock v) (cost v) a).
 - rewrite <-(C.width_eq ready);exact (C.facts ready C.Funding).
 - exact (C.facts ready C.Profile).
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field st].
 - field inp.
 - field (and_left _ _ _ inp).
 - eapply transitive;[|exact (C.facts ready C.SourceFloor)];unfold ArithmeticFusedFuturePhysicalChild.source_floor;ArithmeticFusedZeroSelection.pick.
 - field inp.
 - field inp.
 - field inp.
 - exact fresh.
 - exact (and_left _ _ _ moved).
Defined.
Context (rt nt wt it:term) (H:=frozen s rt nt wt it) (mh:derives G (conditions H)).
Definition compact:=ArithmeticFusedIndexedSlotsPhysical.models G s v rt nt wt it st mh.
Definition terminal:derives G (Le (N.carrier s) (R.terminal (N.carrier s))).
Proof. eapply transitive with (t:=Add (N.carrier s) (N.carrier s));[apply ArithmeticAdditionCancellation.extend_right|unfold R.terminal;ArithmeticFusedZeroSelection.pick]. Defined.
Definition old_limit:derives G (Le (S.bound (origin s)) (R.terminal (N.carrier s))).
Proof. eapply transitive;[|exact terminal]. eapply transitive;[|apply N.base_carrier]. unfold N.base,ArithmeticFusedFutureBinderChoice.base,R.base;ArithmeticFusedZeroSelection.pick. Defined.
Definition source_syntax:derives G (Le (syntax_bound (origin s)) (syntax_bound H)).
Proof. eapply transitive;[apply S.syntax|eapply transitive;[exact old_limit|apply T.syntax_cover]]. Defined.
Definition source_normal:derives G (Le (normal_bound (origin s)) (normal_bound H)).
Proof. eapply transitive;[apply S.normal|eapply transitive;[exact old_limit|apply T.normal_cover]]. Defined.
Definition source_scope:derives G (Le (ArithmeticScopeCarrier.scope_limit (Add (normal_bound (origin s)) (syntax_bound (origin s)))) (syntax_bound H)).
Proof. eapply transitive;[apply S.scope|eapply transitive;[exact old_limit|apply T.syntax_cover]]. Defined.
Definition normalized op xs (h:derives G (ArithmeticNormalizedFacts.fact (src_normal s) (Succ (S.bound (origin s))) op xs)):
 derives G (ArithmeticNormalizedFacts.fact (normal_table H) (Succ (normal_bound H)) op xs).
Proof.
 pose (m:=ArithmeticFusedFutureSourceNormality.models G s v st).
 eapply ArithmeticRelativeModelCarrier.two_model_fact;
 [eapply transitive;[exact old_limit|apply T.normal_cover]|eapply transitive;[exact old_limit|apply T.syntax_cover]|
 exact (and_left _ _ _ m)|exact (original_model _ _ mh)|exact (and_right _ _ _ m)|exact (normal_model _ _ mh)|exact h].
Defined.
Definition environment:derives G (ArithmeticHereditaryNormalSyntax.environment H (depth v) (env v)).
Proof.
 eapply (ArithmeticTypedDestinationCarriers.normal_environment G (K s) H);[field compact|exact mh|field compact| | |field (C.facts ready C.Profile)].
 - eapply transitive;[apply N.normal_base|eapply transitive;[apply N.base_carrier|eapply transitive;[exact terminal|apply T.normal_cover]]].
 - eapply transitive;[apply N.entry_base|eapply transitive;[apply N.base_carrier|eapply transitive;[exact terminal|apply T.entry_cover]]].
Defined.
End Models.
End ArithmeticFusedIndexedNestedNeutralModels.
Print Assumptions ArithmeticFusedIndexedNestedNeutralModels.compact_lift.
Print Assumptions ArithmeticFusedIndexedNestedNeutralModels.environment.
