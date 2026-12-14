(** Actual body/codomain re-entry after an atomic captured contraction.
    Source grades supply the ORIGINAL body typing; append derives its source
    scopes in the compact observer and preserves the same finite envelopes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticTypingOffsetParameters ArithmeticWorkerConstructionSetup ArithmeticOffsetIdentityBudget ArithmeticWorkerBodyParallelResetGrade ArithmeticTypedProductGrades
 ArithmeticFusedFutureFrameEntries ArithmeticFusedCapturedActivation ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedCall
 ArithmeticFusedCapturedIndexCall ArithmeticFusedCapturedIndexReturn ArithmeticFusedCapturedMemory ArithmeticFusedCapturedNumerics
 ArithmeticFusedClosureEnvironment ArithmeticFusedClosureClassifiers ArithmeticFusedClosureIndex ArithmeticFusedSpineBinder
 ArithmeticFusedComputedArgument ArithmeticFusedFutureWorldEnvironment ArithmeticFusedRankOneReplaySyntax ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureMapChoice.
Module ArithmeticFusedCapturedContractionBody.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation ext:=(ArithmeticCheckerProgram.binary GExtend).
Local Abbreviation lam:=(ArithmeticCheckerProgram.binary TLam).
Local Abbreviation pi:=(ArithmeticCheckerProgram.binary TPi).
Local Abbreviation val:=ArithmeticFusedRankOneReplaySyntax.sibling.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let A:=constr:(and_right _ _ _ H) in field A].
Section Body.
Context (G:list formula) (O:parameters) (P:ArithmeticTypingOffsetParameters.parameters) (s:setup)
 (v:ArithmeticFusedFutureFrameEntries.frame) (fn q k C E ann body B r Cod a av b bv X Z u:term)
 (H:ArithmeticFusedCapturedActivation.requirements G O s v)
 (size:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (MEM:derives G (ArithmeticFusedCapturedMemory.origin_point O (K s) P (ArithmeticFusedCapturedPrefix.target s v)
 (bound s) (tick v) (depth v) (context v) fn (pi X Z) q k C E (lam ann body) B))
 (GR:derives G (ArithmeticWorkerBodyParallelResetGrade.fields O k C ann body B r Cod a av b bv))
 (M:derives G (ArithmeticFusedFutureWorldEnvironment.initial (local s v)))
 (PA:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (bound s)))
 (ARG:derives G (ArithmeticFusedComputedArgument.atom (local s v) u X))
 (BP:derives G (Le (pi X Z) (val (bound s)))).
Let Q:=ArithmeticFusedCapturedPrefix.target s v.
Let MO:=ArithmeticFusedCapturedActivation.original H.
Let ST:=ArithmeticFusedCapturedActivation.started H.
Let MK:=ArithmeticFusedCapturedNumerics.worker_conditions G s v ST.
Definition original_body:derives G (ArithmeticTypedEnvironmentSyntax.typing O (Succ k) (ext C ann) body Cod).
Proof. field GR. Defined.
Definition index_room:derives G (Le (Succ q) (bound s)).
Proof.
 rewrite size;eapply (ArithmeticFusedClosureIndex.live_append_room G (width s) (duration s) q k (tick v)).
 - field MEM.
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;
   exact (ArithmeticCheckerFacts.field_bound G _ _ _ [Succ k;ext C ann;body;Cod] 0 original_body)|].
   eapply transitive;[apply ArithmeticFusedCapturedNumerics.normal_old|exact (ArithmeticFusedCapturedActivation.source_bound H)].
 - exact (ArithmeticFusedCapturedNumerics.elapsed G s v ST).
Defined.
Let BQ:=index_room.
Definition domain:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K s) Zero (depth v) E ann X).
Proof.
 assert (PV:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K s) Zero (depth v) E B (pi X Z))) by (field MEM).
 assert (RP:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K s) Zero (depth v) E (pi ann Cod) (pi X Z))).
 { eapply ArithmeticFactTransport.transport;[|exact PV];do 3 (split;[apply eq_reflexivity|]);split;
   [eapply and_left;exact GR|split;[apply eq_reflexivity|exact tt]]. }
 exact (ArithmeticFusedSpineBinder.annotation G (K s) false Zero (depth v) E ann Cod X Z MK RP).
Defined.
Definition envelope:derives G (ArithmeticFusedClosureEnvironment.enveloped O P Q (K s) (bound s)
 (Succ q) (Succ k) (ext C ann) (depth v) (context v) (ext E u)).
Proof.
 assert (HE:derives G (ArithmeticFusedClosureEnvironment.enveloped O P Q (K s) (bound s) q k C (depth v) (context v) E)) by (field MEM).
 assert (BI:derives G (Le (worker_bound (K s)) (ArithmeticTypingOffsetParameters.src_bound Q))).
 { change (derives G (Le (worker_bound (K s)) (ArithmeticTypingOffsetParameters.src_bound (target s)))).
   exact (ArithmeticFusedComputedArgument.worker_input G (origin s) (worker s) (width s) (bound s) (price s) (duration s)
   (ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s)) Zero Zero (fun _=>Zero)). }
 assert (SC:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.scope_table Q) (Succ (ArithmeticTypingOffsetParameters.scope_bound Q))
 ArithmeticCheckerProgram.Context [depth v;context v])).
 { exact (ArithmeticFusedCapturedPrefix.target_scope G s v ST). }
 assert (BV:derives G (Le X (val (bound s)))) by
 (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact BP]).
 eapply (ArithmeticFusedClosureEnvironment.append_typed G (local s v) O P k C E ann u X q body Cod);
 [exact M|exact MO|exact PA|exact BI|exact SC|exact (ArithmeticFusedCapturedActivation.wellformed H)|exact BQ|
 eapply and_left;exact HE|field GR|exact domain|exact ARG|exact BV|eapply and_right;exact HE].
Defined.
Definition inputs:derives G (ArithmeticFusedCapturedIndexReturn.inputs O P s v (Succ q) (Succ k) (ext C ann) (ext E u) body Cod b bv r).
Proof.
 assert (CALL:derives G (ArithmeticFusedCapturedIndexCall.inputs false Zero O P s v (Succ q) (Succ k) (ext C ann) (ext E u) body Cod)).
 { unfold ArithmeticFusedCapturedIndexCall.inputs,ArithmeticFusedCapturedIndexCall.core;
   do 12 (apply and_intro;[first [exact BQ|exact (ArithmeticFusedCapturedActivation.width_bound H)|exact (ArithmeticFusedCapturedActivation.funded H)|
   exact ST|exact (ArithmeticFusedCapturedActivation.source_bound H)|exact (ArithmeticFusedCapturedActivation.time_bound H)|
   exact (ArithmeticFusedCapturedActivation.span_bound H)|exact MO|exact (ArithmeticFusedCapturedActivation.prefix H)|
   field GR|eapply and_left;exact envelope]|]);exact (ArithmeticFusedCapturedActivation.wellformed H). }
 unfold ArithmeticFusedCapturedIndexReturn.inputs;apply and_intro;[exact CALL|].
 apply and_intro;[field GR|apply and_intro;[field GR|]].
 assert (BD:derives G (ArithmeticTypedProductGrades.bounds av bv r)) by (field GR);eapply and_right;exact BD.
Defined.
Definition total:derives G (ArithmeticFusedCapturedMemory.answer O (K s) (interpretation s) P Q (bound s)
 (Succ q) (tick v) (ArithmeticFusedCapturedNumerics.width O s) (Succ k) (ext C ann)
 (depth v) (context v) (ext E u) body Cod b r).
Proof.
 eapply ArithmeticFusedCapturedMemory.total;
 [exact inputs|eapply and_right;exact envelope|apply ArithmeticFusedClosureIndex.live_append;field MEM].
Defined.
End Body.
End ArithmeticFusedCapturedContractionBody.
Print Assumptions ArithmeticFusedCapturedContractionBody.domain.
Print Assumptions ArithmeticFusedCapturedContractionBody.envelope.
Print Assumptions ArithmeticFusedCapturedContractionBody.total.
Print Assumptions ArithmeticFusedCapturedContractionBody.index_room.
