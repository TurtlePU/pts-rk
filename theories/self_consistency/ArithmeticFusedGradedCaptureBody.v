(** The captured body belongs to its own original observer. Use the
    rank-zero captured-call theorem in that observer. The main function
    and argument supply their actual rank-one witnesses, including the
    argument's atomicity and the product classifier's code bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticFusedIndexedNestedOperands StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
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
Module ArithmeticFusedGradedCaptureBody.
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

Definition initial G s v w Z (ready:R.ready G s v w Z):
 derives G (ArithmeticFusedFutureWorldEnvironment.initial (local s v)).
Proof.
 pose proof (R.width_eq ready) as hw;pose proof (R.bound_eq ready) as hm.
 destruct s as [O N W maps a R0 Nc Rw Iw q C0 D0 width m credit h].
 cbn [ArithmeticFusedFutureFrameEntries.width bound duration] in hw,hm;subst width m.
 eapply (ArithmeticFusedFuturePhysicalChild.initial G O N W maps a R0 Nc Rw Iw q C0 D0 w h v credit);
 first [exact (R.facts ready R.Funding)|exact (R.facts ready R.Started)|exact (R.facts ready R.SourceFloor)|
   exact (R.facts ready R.Profile)|exact (R.facts ready R.Window)].
Defined.
Section Actual.
Variables (G:list formula) (s:setup) (v:frame) (w Z g:term) (ready:R.ready G s v w Z).
Let L:=local s v.
Let M:=initial G s v w Z ready.
Let start:=R.facts ready R.Started.
Local Abbreviation point t T u V := (ArithmeticFusedResidualResult.point L (ArithmeticFusedFutureGuardedFrame.worlds s v)
   (ArithmeticFusedGradedFunding.seed s) g t T u V).
Definition argument t T u X (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) t T))
 (joined:derives G (point t T u X))
 (zero_type:derives G (ArithmeticTypedEnvironmentSyntax.classified (interpretation s) Zero (depth v) (context v) X)):
 derives G (A.atom L u X).
Proof. eapply (ArithmeticFusedIndexedNestedOperands.argument G s v w Z ready M);[exact typed|eapply and_left;exact joined|exact zero_type]. Defined.
Definition classifier_price f T fn X out (ty:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) f T))
 (output:derives G (point f T fn (pi X out))):
 derives G (Le (pi X out) (ArithmeticFusedRankOneReplaySyntax.sibling (bound s))).
Proof. eapply (ArithmeticFusedIndexedNestedOperands.classifier_price G s v w Z ready M);[exact ty|eapply and_left;exact output]. Defined.
Definition body O P f T arg U fn q k C E ann tm B r Cod a av b bv X out u
 (captured:ArithmeticFusedCapturedActivation.requirements G O s v)
 (mem:derives G (ArithmeticFusedCapturedMemory.origin_point O (K s) P (ArithmeticFusedCapturedPrefix.target s v)
  (bound s) (tick v) (depth v) (context v) fn (pi X out) q k C E (lam ann tm) B))
 (grades:derives G (ArithmeticWorkerBodyParallelResetGrade.fields O k C ann tm B r Cod a av b bv))
 (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (bound s)))
 (ft:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) f T))
 (fn_result:derives G (point f T fn (pi X out)))
 (arg_ty:derives G (ArithmeticTypedEnvironmentSyntax.typing (classifier s) (arity v) (domain v) arg U))
 (arg_result:derives G (point arg U u X))
 (zero_type:derives G (ArithmeticTypedEnvironmentSyntax.classified (interpretation s) Zero (depth v) (context v) X)):
 derives G (ArithmeticFusedCapturedMemory.answer O (K s) (interpretation s) P (ArithmeticFusedCapturedPrefix.target s v)
   (bound s) (Succ q) (tick v) (ArithmeticFusedCapturedNumerics.width O s) (Succ k) (ext C ann)
   (depth v) (context v) (ext E u) tm Cod b r).
Proof.
 eapply ArithmeticFusedCapturedContractionBody.total;[exact captured|exact (R.bound_eq ready)|exact mem|exact grades|
   exact M|exact reserve|exact (argument _ _ _ _ arg_ty arg_result zero_type)|exact (classifier_price _ _ _ _ _ ft fn_result)].
Defined.
End Actual.
End ArithmeticFusedGradedCaptureBody.
Print Assumptions ArithmeticFusedGradedCaptureBody.argument.
Print Assumptions ArithmeticFusedGradedCaptureBody.body.
