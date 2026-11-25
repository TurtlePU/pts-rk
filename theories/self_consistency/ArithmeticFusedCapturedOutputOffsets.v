(** Construct both offset witnesses from the compact evaluator itself.
    Its normal environment puts each replacement output in the worker's
    existing scope model, which fits in the physical offset input. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticFusedCapturedReturnEdge
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetReamount ArithmeticTypingOffsetTransport
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionWitnesses
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureInsertionBinder ArithmeticFusedFutureWindow
 ArithmeticFusedClosureEnvironment ArithmeticFusedCapturedMemory.
Module ArithmeticFusedCapturedOutputOffsets.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module C:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module Z:=ArithmeticOffsetSubstitutionWitnesses.ArithmeticOffsetSubstitutionWitnesses.
Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation run:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation normal_env:=ArithmeticHereditaryNormalSyntax.environment.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].

Definition at_world G P n D d I k X t
 (model:derives G (ArithmeticTypingOffsetSetup.conditions (W.core P)))
 (world:derives G (W.world P d I n D k X)) (scope:derives G (sc (W.core P) n t)):
 derives G (Z.one (Q.substitutions (W.core P)) k d t).
Proof.
 pose proof (and_right _ _ _ world) as ctx.
 pose (p:=ArithmeticTypingOffsetReamount.at_amount (W.core P) d I).
 pose proof (ArithmeticFusedFutureInsertionBinder.admissible G _ _ _ _ _ _ _ model ctx) as mi.
 eapply (Z.construct_one G _ n k d t).
 - exact (ArithmeticTypingOffsetModels.substitution_conditions _ _ model).
 - eapply transitive;[field ctx|exact (ArithmeticTypingOffsetModels.amount_input_bound _ _ model)].
 - eapply (ArithmeticTypingOffsetTransport.cutoff G p n D k X);[exact mi|field ctx].
 - exact scope.
Defined.

Definition answer G s v w z (ready:R.ready G s v w z) O P Q0 m q clock a C0 n D E t B b r y V d I k X
 (en:derives G (ArithmeticFusedClosureEnvironment.enveloped O P Q0 (C.source (worker s)) m q a C0 n D E))
 (got:derives G (ArithmeticFusedCapturedMemory.answer_point O (C.source (worker s)) (interpretation s)
   P Q0 m q clock a C0 n D E t B b r y V))
 (world:derives G (W.world (ArithmeticFusedFutureGuardedFrame.worlds s v) d I n D k X)):
 derives G (And (Z.one (Q.substitutions (target s)) k d y) (Z.one (Q.substitutions (target s)) k d V)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ en))) as env.
 assert (normal:derives G (normal_env (C.source (worker s)) n E)) by (field env).
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ got))) as outputs.
 pose proof (ArithmeticFusedFutureWindow.prefix _ _ _ (R.facts ready R.Started)) as mp.
 apply and_intro; eapply (at_world G (ArithmeticFusedFutureGuardedFrame.worlds s v) n D d I k X);
   [exact mp|exact world|eapply (ArithmeticFusedCapturedReturnEdge.scope_output G s v (R.facts ready R.Started) (R.facts ready R.Funding));[exact normal|field outputs]|
    exact mp|exact world|eapply (ArithmeticFusedCapturedReturnEdge.scope_output G s v (R.facts ready R.Started) (R.facts ready R.Funding));[exact normal|field outputs]].
Defined.
End ArithmeticFusedCapturedOutputOffsets.
Print Assumptions ArithmeticFusedCapturedOutputOffsets.answer.
