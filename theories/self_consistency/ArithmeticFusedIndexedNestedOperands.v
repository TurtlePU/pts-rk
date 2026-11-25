(** The computed argument atom and product price depend on the literal joined rows at any grade and seed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticFusedFutureComputedEntry StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetReamount ArithmeticWorkerConstructionSetup ArithmeticOffsetIdentityBudget
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureWorldEnvironment
 ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureZeroImage ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedFuturePhysicalChild ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureMapChoice
 ArithmeticFusedFutureBinderChoice ArithmeticFusedEnvironmentWidth ArithmeticFusedPhysicalPrices
 ArithmeticFusedGradedFunding ArithmeticFusedResidualResult ArithmeticFusedComputedArgument
 ArithmeticFusedRankOneReplaySyntax ArithmeticFusedMixedSubstitutions ArithmeticFusedAtomicAppendBudget
 ArithmeticFusedCapturedActivation ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedNumerics
 ArithmeticFusedCapturedMemory ArithmeticWorkerBodyParallelResetGrade ArithmeticFusedCapturedContractionBody.
Module ArithmeticFusedIndexedNestedOperands.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module A:=ArithmeticFusedComputedArgument.ArithmeticFusedComputedArgument.
Local Abbreviation lam := (binary StructuralCodes.TLam).
Local Abbreviation pi := (binary StructuralCodes.TPi).
Local Abbreviation ext := (binary StructuralCodes.GExtend).
Local Abbreviation K s := (ArithmeticWorkerConstructionSetup.source (worker s)).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let next:=constr:(and_right _ _ _ h) in field next].

Section Actual.
Variables (G:list formula) (s:setup) (v:frame) (w Z:term) (ready:R.ready G s v w Z).
Let L:=local s v.
Context (M:derives G (ArithmeticFusedFutureWorldEnvironment.initial L)).
Let start:=R.facts ready R.Started.
Definition argument t T u X (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) t T))
 (actual:derives G (ArithmeticFusedFutureComputedEntry.joined L t T u X))
 (zero_type:derives G (ArithmeticTypedEnvironmentSyntax.classified (interpretation s) Zero (depth v) (context v) X)):
 derives G (A.atom L u X).
Proof.
 assert (scoped:derives G (And (Le t (bound s)) (ArithmeticCheckerFacts.fact (syntax_table (K s))
     (Succ (syntax_bound (K s))) Scope [arity v;t]))).
 { apply and_intro;[exact (ArithmeticFusedPhysicalPrices.source_bound G s v w Z ready _ _ 2 typed)|
     exact (and_left _ _ _ (ArithmeticFusedPhysicalPrices.source_scopes G s v w Z ready _ _ typed))]. }
 pose proof (A.value G L t u M scoped (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ actual)))) as output.
 assert (shared:derives G (ArithmeticFusedFutureZeroImage.shared
     (ArithmeticFusedFutureWorldEnvironment.prefixes L) (interpretation s))).
 { pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ start))))) as sh.
   apply and_intro;[exact (R.facts ready R.Window)|exact (and_right _ _ _ sh)]. }
 unfold A.atom;do 3 (apply and_intro;[field output|]);apply and_intro.
 - eapply (ArithmeticFusedMixedSubstitutions.rigid _ (interpretation s) (depth v) (context v) u X);
   [field shared|apply and_intro;field (and_left _ _ _ actual)|exact zero_type].
 - eapply (ArithmeticFusedFutureZeroImage.support_from_input _ L _ t T u X);[exact actual| |exact shared].
   exact (A.worker_input G (origin s) (worker s) (width s) (bound s) (price s) (duration s)
     (ArithmeticFusedFutureBinderChoice.data (worker s) (original_ctx s) (original_target s) (duration s)) Zero Zero (fun _=>Zero)).
Defined.
Definition classifier_price f T fn X out (ty:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) f T))
 (joined:derives G (ArithmeticFusedFutureComputedEntry.joined L f T fn (pi X out))):
 derives G (Le (pi X out) (ArithmeticFusedRankOneReplaySyntax.sibling (bound s))).
Proof.
 eapply and_left;eapply (A.value G L T (pi X out) M).
 - apply and_intro;[exact (ArithmeticFusedPhysicalPrices.source_bound G s v w Z ready _ _ 3 ty)|
     exact (and_right _ _ _ (ArithmeticFusedPhysicalPrices.source_scopes G s v w Z ready _ _ ty))].
 - exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ joined)))).
Defined.
End Actual.
End ArithmeticFusedIndexedNestedOperands.
Print Assumptions ArithmeticFusedIndexedNestedOperands.argument.
Print Assumptions ArithmeticFusedIndexedNestedOperands.classifier_price.
