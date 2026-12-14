(** The normalized program with selective closure origins has the same
    three structural branches. The physical root supplies the older model
    and its identity reserve. The row hypotheses carry the memory of the
    actual environment, including for a variable returning a lambda. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup ArithmeticOffsetIdentityBudget
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureFamilyInduction
 ArithmeticFusedFutureLiftedBudget ArithmeticFusedSourceRange ArithmeticFusedStagedDispatch
 ArithmeticFusedMemorySource ArithmeticFusedMemoryLeaf.
Module ArithmeticFusedMemoryDispatch.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module D:=ArithmeticFusedFutureFamilyInduction.ArithmeticFusedFutureFamilyInduction.
Module X:=ArithmeticFusedMemorySource.ArithmeticFusedMemorySource.
Module A:=ArithmeticFusedStagedDispatch.ArithmeticFusedStagedDispatch.
Local Abbreviation Fwidth P:=(ArithmeticFusedFutureLiftedBudget.width
 (ArithmeticFusedFutureFrameFamily.entry_size P) (ArithmeticFusedFutureFrameFamily.horizon P)).
Record ready G P (data:X.retained) := Ready {
 physical : D.ready G P;
 original : derives G (conditions (X.observer data));
 identity_credit : derives G (Le (ArithmeticOffsetIdentityBudget.reserve (X.observer data)) (Fwidth P))
}.
Definition methods : A.methods X.observation.
Proof.
 refine (A.Methods X.observation (fun G P data => ready G P data) _ _ _ _).
 - intros G P data known;exact (physical _ _ _ known).
 - intros G J f P data mv [physical0 model credit]. constructor.
   + exact (D.transport G J f mv P physical0).
   + pose proof (mv _ model) as h;rewrite conditions_rename in h;exact h.
   + pose proof (mv _ credit) as h;cbn [rename_formula] in h.
     rewrite ArithmeticOffsetIdentityBudget.reserve_ren,ArithmeticFusedFutureLiftedBudget.width_ren in h;exact h.
 - intros G P data e [physical0 model credit]. constructor;[|exact model|exact credit].
   destruct physical0;eapply D.Ready;eassumption.
 - intros G P data g k C0 kind code A0 [physical0 model credit] typed.
   destruct physical0 as [s k0 n0 w e Z width_eq bound_eq orig fund common small paid].
   eapply ArithmeticFusedMemoryLeaf.leaf;try eassumption.
   rewrite width_eq;exact credit.
Defined.
Definition structural := A.structural X.observation methods.
Definition critical := A.critical X.observation methods.
Definition dispatch := A.dispatch X.observation methods.
Definition original_typing := A.original_typing X.observation methods.
End ArithmeticFusedMemoryDispatch.
Print Assumptions ArithmeticFusedMemoryDispatch.methods.
Print Assumptions ArithmeticFusedMemoryDispatch.dispatch.
Print Assumptions ArithmeticFusedMemoryDispatch.original_typing.
