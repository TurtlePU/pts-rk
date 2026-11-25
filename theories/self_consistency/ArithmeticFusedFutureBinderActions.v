(** Renaming the simultaneous prefix choice preserves every selected table
    and the actual common worker. These identities also apply in the scope
    of an existentially computed annotation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticSupportedLiftActions ArithmeticNumericEnvelopes
 ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticFixedOriginInterpretation ArithmeticFusedFutureTyping ArithmeticFusedFutureZeroImage
 ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureCommonObserver ArithmeticFusedFutureFrameModels ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureMapChoice.
Module ArithmeticFusedFutureBinderActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticClauseFormula.ArithmeticClauseFormula.
Module C:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module P:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module B:=ArithmeticFusedFutureBinderChoice.ArithmeticFusedFutureBinderChoice.
Module V:=ArithmeticFusedFutureObserverChoice.ArithmeticFusedFutureObserverChoice.
Local Abbreviation rn:=rename_term.
Local Abbreviation nr:=ArithmeticHereditaryNormalSetup.rename_parameters.
Definition tables f a:=B.Tables (rn f (B.srct a)) (rn f (B.srcn a)) (fun i=>rn f (B.srcm a i)) (rn f (B.dstt a)) (rn f (B.dstn a)) (fun i=>rn f (B.dstm a i)) (rn f (B.wrk a)) (rn f (B.ent a)).
Lemma source_ren O W D X h a f:P.rename_parameters f (B.source_prefix O W D X h a)=B.source_prefix (nr f O) (C.rename_parameters f W) (rn f D) (rn f X) (rn f h) (tables f a).
Proof. unfold B.source_prefix;rewrite ArithmeticSupportedLiftActions.selected_rename,B.source_ren,B.raw_ren,B.data_ren;reflexivity. Qed.
Lemma target_ren O W D X w m z h a f:P.rename_parameters f (B.target_prefix O W D X w m z h a)=
 B.target_prefix (nr f O) (C.rename_parameters f W) (rn f D) (rn f X) (rn f w) (rn f m) (rn f z) (rn f h) (tables f a).
Proof. unfold B.target_prefix;rewrite V.prefix_at_ren,B.raw_ren,B.data_ren;reflexivity. Qed.
Lemma high_ren O W D X w m z h a f:nr f (B.high O W D X w m z h a)=B.high (nr f O) (C.rename_parameters f W) (rn f D) (rn f X) (rn f w) (rn f m) (rn f z) (rn f h) (tables f a).
Proof. unfold B.high;rewrite ArithmeticFusedFutureCommonObserver.obs_ren,target_ren,V.hi_ren;reflexivity. Qed.
Lemma costs_ren O W Q J w m z h f:rename_formula f (V.costs O W Q J w m z h)=V.costs (nr f O) (C.rename_parameters f W) (P.rename_parameters f Q) (nr f J) (rn f w) (rn f m) (rn f z) (rn f h).
Proof. unfold V.costs,ArithmeticNormalizedProgram.query;cbn [rename_formula];rewrite ArithmeticNumericEnvelopes.head_limit_rename,!ArithmeticScopeCarrier.scope_limit_rename,
 ArithmeticNormalCallBounds.both_rename,V.vis_ren,V.rep_ren,ArithmeticCallSyntax.invoke_rename;cbn [map];rewrite ArithmeticFixedOriginInterpretation.seed_rename;reflexivity. Qed.
Lemma obs_ren O W Q J w m z h f:rename_formula f (V.chosen O W Q J w m z h)=V.chosen (nr f O) (C.rename_parameters f W) (P.rename_parameters f Q) (nr f J) (rn f w) (rn f m) (rn f z) (rn f h).
Proof. unfold V.chosen;cbn [rename_formula];rewrite ArithmeticFusedFutureTyping.interpretation_ren,ArithmeticFusedFutureZeroImage.shared_ren,costs_ren;reflexivity. Qed.
Lemma choice_ren O W D X w m z h a f:rename_formula f (B.chosen O W D X w m z h a)=B.chosen (nr f O) (C.rename_parameters f W) (rn f D) (rn f X) (rn f w) (rn f m) (rn f z) (rn f h) (tables f a).
Proof. unfold B.chosen;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,obs_ren,source_ren,target_ren,high_ren;reflexivity. Qed.
Lemma instance_ren O W L Q J w h k D n X E z f:ArithmeticFusedFutureWorldEnvironment.ren f (ArithmeticFusedFutureFrameModels.instance O W L Q J w h k D n X E z)=
 ArithmeticFusedFutureFrameModels.instance (nr f O) (C.rename_parameters f W) (ArithmeticFusedFutureMapChoice.L.rename_parameters f L) (P.rename_parameters f Q) (nr f J) (rn f w) (rn f h) (rn f k) (rn f D) (rn f n) (rn f X) (rn f E) (rn f z).
Proof. unfold ArithmeticFusedFutureFrameModels.instance,ArithmeticFusedFutureWorldEnvironment.ren,ArithmeticFusedFutureWorldEnvironment.action;cbn [ArithmeticFusedFutureWorldEnvironment.construction ArithmeticFusedFutureWorldEnvironment.maps ArithmeticFusedFutureWorldEnvironment.prefixes ArithmeticFusedFutureWorldEnvironment.source ArithmeticFusedFutureWorldEnvironment.target ArithmeticFusedFutureWorldEnvironment.ceiling ArithmeticFusedFutureWorldEnvironment.width ArithmeticFusedFutureWorldEnvironment.arity ArithmeticFusedFutureWorldEnvironment.domain ArithmeticFusedFutureWorldEnvironment.depth ArithmeticFusedFutureWorldEnvironment.context ArithmeticFusedFutureWorldEnvironment.env];rewrite ArithmeticFusedFutureMapChoice.visible_ren;reflexivity. Qed.
End ArithmeticFusedFutureBinderActions.
