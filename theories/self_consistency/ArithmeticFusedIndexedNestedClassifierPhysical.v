(** Match both independently computed classifiers at the original physical
    window, using its actual low receipt and its stored high normality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureWindow ArithmeticFusedFutureGuardedCompletion ArithmeticWorkerConstructionSetup
 ArithmeticFusedCapturedNumerics ArithmeticFusedCapturedMemory ArithmeticFusedCapturedSlotOriginReturn ArithmeticWorkerBodyParallelResetGrade
 ArithmeticFusedIndexedNestedClassifierRead ArithmeticFusedIndexedNestedClassifier ArithmeticFusedIndexedNestedNeutralSupply.
Module ArithmeticFusedIndexedNestedClassifierPhysical.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Definition models G s v (st:derives G (start s v)):derives G (ArithmeticFusedIndexedNestedClassifierRead.models (interpretation s)
 (Q.src_bound (target s))(Q.src_original (target s))(Q.src_aux (target s))).
Proof.
 pose (mq:=ArithmeticFusedFutureWindow.prefix G s v st).
 pose (grow:=ArithmeticTypingOffsetModels.source_target_bound G (target s) mq).
 apply and_intro;[exact (ArithmeticFusedFutureGuardedCompletion.target_model G s v st)|apply and_intro].
 - exact (ArithmeticTypingOffsetSetup.source_original _ _ mq).
 - apply and_intro;[exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ mq)|apply and_intro;[exact grow|]].
   eapply transitive;[exact grow|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ _ mq)].
Defined.
Definition matched G O s v w box a p P Q0 W m q q' tick seed g k C0 E ann t T returned r B c cv b bv x Z
 (ready:C.ready G s v w box) (inputs:derives G (ArithmeticFusedIndexedNestedNeutralSupply.data s v a p))
 (old:derives G (ArithmeticFusedCapturedMemory.origin_point O (K s) P Q0 m tick (depth v) (context v) returned
 (pi (p 15)(p 17)) q k C0 E (lam ann t) T))
 (formed:derives G (ArithmeticWorkerBodyParallelResetGrade.fields O k C0 ann t T r B c cv b bv))
 (ret:derives G (ArithmeticFusedCapturedSlotOriginReturn.returned O (K s) (interpretation s) P Q0 W m q' tick seed g (Succ k)(ext C0 ann)
 (depth v)(context v)(ext E (p 18)) t B b r x Z)):derives G (Eq Z (p 19)).
Proof.
 pose (st:=C.facts ready C.Started).
 eapply (ArithmeticFusedIndexedNestedClassifier.captured G O (K s) (interpretation s) P Q0 W m q q' tick seed g k C0 E (depth v) (context v)
 ann t T returned r B c cv b bv (p 15)(p 17)(p 18) x Z (p 19) (Q.src_bound (target s))(Q.src_original (target s))(Q.src_aux (target s)));
 [exact (ArithmeticFusedCapturedNumerics.worker_conditions _ _ _ st)|exact (models G s v st)|exact old|exact formed|exact ret|
 exact (ArithmeticFusedIndexedNestedNeutralSupply.physical G s v w box a p ready inputs)].
Defined.
End ArithmeticFusedIndexedNestedClassifierPhysical.
Print Assumptions ArithmeticFusedIndexedNestedClassifierPhysical.matched.
