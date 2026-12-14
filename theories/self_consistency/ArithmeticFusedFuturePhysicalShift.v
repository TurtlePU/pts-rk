(** Re-enter the compact induction with the actual four new tables and
    shifted environment returned by a binder. A source judgment for the
    proper body supplies well-formedness of its extended source context. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetInsertion ArithmeticNormalizedProgram ArithmeticTypingContext ArithmeticSupportedLiftInstances ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedLiftResult ArithmeticLiftedEnvironmentSyntax
 ArithmeticJointWorkerData ArithmeticJointFrameSyntax ArithmeticFusedZeroSelection ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureLiftedReplay ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureFrameEntries ArithmeticFusedFuturePhysicalChild ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureBinderReturn ArithmeticHereditaryProgram ArithmeticTypedDestinationCarriers ArithmeticJointWorkerHelpers.
Module ArithmeticFusedFuturePhysicalShift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module E:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module Z:=ArithmeticFusedFutureLiftedBudget.ArithmeticFusedFutureLiftedBudget.
Module B:=ArithmeticFusedFutureBinderChoice.ArithmeticFusedFutureBinderChoice.
Module Y:=ArithmeticFusedFutureCompactChoice.ArithmeticFusedFutureCompactChoice.
Module K:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module D:=ArithmeticJointWorkerData.ArithmeticJointWorkerData.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation ext x a:=(binary GExtend x a).
Local Abbreviation wf N c k x:=(fact N (Succ c) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [k;x]).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Module L:=ArithmeticFusedFutureLiftedReplay.ArithmeticFusedFutureLiftedReplay.
Module T:=ArithmeticFusedFutureBinderReturn.ArithmeticFusedFutureBinderReturn.
Import Z.
Local Abbreviation src:=K.source.
Local Abbreviation sh:=ArithmeticSupportedLiftResult.shifted.
Local Abbreviation nn N l c a:=(ArithmeticSupportedLiftInstances.output N l c a).
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.environment.
Definition observed G O L0 W N w h d n k E C Y0 t c a (M0:derives G (Y.funded L0 W (width w h) h)) (valid:derives G (state (src W) N w d n k E))
 (D:derives G (Le d h)) (MO:derives G (conditions O)) (MN:derives G (conditions N)) (sb:derives G (Le (syntax_bound O) w))
 (ctx:derives G (ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) ArithmeticCheckerProgram.Context [k;C]))
 (s:derives G (scoped N n k E)) (nf:derives G (normal N n E)) (mm:derives G (conditions (nn N t c a))) (SH:derives G (sh (nn N t c a) E Y0)):
 derives G (L.lifted (src W) n k E Y0).
Proof.
 pose (NN:=nn N t c a).
 assert (inc:derives G (carries N NN)) by (apply carries_next;apply and_intro;apply reflexive).
 assert (valid0:derives G (state (src W) NN w d n k E)) by (apply and_intro;[apply carries_next;field valid|field valid]).
 assert (es:derives G (scoped NN n k E)) by (eapply (ArithmeticTypedDestinationCarriers.worker _ N NN ArithmeticHereditaryProgram.EnvScope);[exact MN|exact mm|field inc|field inc|exact s]).
 assert (en:derives G (normal NN n E)) by (eapply (ArithmeticTypedDestinationCarriers.normal_environment _ N NN);[exact MN|exact mm|field inc|apply ArithmeticJointWorkerHelpers.source_normal|apply ArithmeticJointWorkerHelpers.source_entry|exact nf]).
 pose proof (inputs _ _ _ _ _ _ _ _ _ _ _ _ M0 valid0 D MO mm sb ctx es en) as I.
 pose proof (L.advance _ O NN (src W) (m w h) k C n E Y0 I ltac:(field valid) ltac:(field valid) SH) as low.
 exact low. Defined.
Definition target G s v w A X H0 e I a (old:derives G (E.start s v))
 (fund:derives G (Y.funded (E.maps s) (E.worker s) (width w (E.duration s)) (E.duration s)))
 (pr:derives G (T.state s v w)) (floor:derives G (Le (ArithmeticFusedFuturePhysicalChild.source_floor (E.classifier s)) w))
 (fresh:derives G (conditions (T.worker s v a)))
 (lifted:derives G (ArithmeticSupportedLiftResult.point (E.classifier s) (E.source s) (E.target s) (T.worker s v a) (E.storage (T.frame s v A X H0 e I)) one (E.source_depth v) (E.original_ctx s) (E.target_depth v) (E.original_target s) (E.passed v) (E.arity v) (E.domain v) (E.depth v) (E.context v) A X (E.env v) H0)):
 derives G (sh (E.interpretation s) (E.env v) H0).
Proof.
 pose proof (and_right _ _ _ (and_left _ _ _ old)) as spec.
 pose proof (and_left _ _ _ (and_right _ _ _ spec)) as interp.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ spec))) as cc.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ old))))))))) as input.
 assert (ss:derives G (Le (syntax_bound (E.classifier s)) w)) by (eapply transitive;[|exact floor];unfold ArithmeticFusedFuturePhysicalChild.source_floor;ArithmeticFusedZeroSelection.pick).
 pose proof (observed G (E.classifier s) (E.maps s) (E.worker s) (E.physical s) w (E.duration s) (E.passed v) (E.depth v) (E.arity v) (E.env v) (E.domain v) H0 (E.clock v) (E.cost v) a fund pr ltac:(eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field old]) ltac:(field old) ltac:(field (and_left _ _ _ input)) ss ltac:(field input) ltac:(field input) ltac:(field input) fresh ltac:(field lifted)) as witness.
 eapply (ArithmeticTypedDestinationCarriers.worker _ (src (E.worker s)) (E.interpretation s) ArithmeticHereditaryProgram.EnvShift);
 [exact (K.source_conditions _ _ (and_left _ _ _ (and_right _ _ _ fund)))|field interp|field cc|field cc|field (and_left _ _ _ witness)].
Defined.
End ArithmeticFusedFuturePhysicalShift.
Print Assumptions ArithmeticFusedFuturePhysicalShift.target.
