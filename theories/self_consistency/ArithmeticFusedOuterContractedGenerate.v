(** The caller's existing replay profile and the original application typing
    supply all compact-application inputs when the computed head is a lambda. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureLiftedReplay ArithmeticFusedRankOneReplaySyntax
 ArithmeticFusedFutureSourceNormality ArithmeticFusedFutureTypingDepth
 ArithmeticFusedPhysicalPrices ArithmeticFusedOuterContractedCompact ArithmeticWorkerConstructionSetup.
Module ArithmeticFusedOuterContractedGenerate.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation one:=(Succ Zero).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let b:=constr:(and_right _ _ _ h) in field b].
Definition generate G s v w z f u A D h U (r:ArithmeticFusedFutureFamilyContext.ready G s v w z)
 (source:derives G (typing (origin s) (arity v) (domain v) (app f u) A))
 (head:derives G (replaced (K s) one (depth v) (env v) f (lam D h)))
 (arg:derives G (replaced (K s) one (depth v) (env v) u U))
 (atomic:derives G (Not (lambda U))):
 derives G (ArithmeticFusedOuterContractedCompact.result (K s) (depth v) (env v) f u).
Proof.
 pose (st:=ArithmeticFusedFutureFamilyContext.facts r ArithmeticFusedFutureFamilyContext.Started).
 assert (setup0:derives G (ArithmeticFusedFutureLiftedReplay.input (classifier s) (physical s) (K s) (bound s)
 (arity v) (domain v) (depth v) (env v))) by (field st).
 pose (room:=and_left _ _ _ setup0). pose (pr:=ArithmeticFusedFutureFamilyContext.facts r ArithmeticFusedFutureFamilyContext.Profile).
 pose (mo:=ArithmeticFusedFutureFamilyContext.facts r ArithmeticFusedFutureFamilyContext.OriginModel).
 pose (ty:=ArithmeticFusedFutureTypingDepth.original_fact G s v _ _ st
 (ArithmeticFusedFutureSourceNormality.original G s v _ _ mo st source)).
 eapply (ArithmeticFusedOuterContractedCompact.generate G (K s) (bound s) (arity v) (depth v) (env v) f u D h U).
 unfold ArithmeticFusedOuterContractedCompact.inputs;apply and_intro.
 - unfold ArithmeticFusedRankOneReplaySyntax.room;repeat first [field room|apply reflexive|apply and_intro].
 - do 3 (apply and_intro;[field setup0|]);apply and_intro;[exact (ArithmeticFusedPhysicalPrices.source_bound G s v w z r _ _ 2 ty)|].
   apply and_intro;[field pr|].
   apply and_intro;[field pr|apply and_intro;[exact (and_left _ _ _ (ArithmeticFusedPhysicalPrices.source_scopes G s v w z r _ _ ty))|]].
   apply and_intro;[exact head|apply and_intro;assumption].
Defined.
End ArithmeticFusedOuterContractedGenerate.
Print Assumptions ArithmeticFusedOuterContractedGenerate.generate.
