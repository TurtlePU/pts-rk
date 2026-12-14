(** Residual validity for a literal destination variable at any remaining
    window. Its type and lookup are read from the same destination observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureLeaves
 ArithmeticFusedLookupRecovery ArithmeticFusedCapturedLeafPaths ArithmeticFusedResidualObservation ArithmeticFusedGradedPaths
 ArithmeticFusedScopedVariablePaths ArithmeticFusedScopedVariable ArithmeticFusedIndexedSlots.
Module ArithmeticFusedIndexedLiftVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module I:=ArithmeticFusedIndexedSlots.ArithmeticFusedIndexedSlots.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Definition variable G (P:W.parameters) N seed g n D a A
 (size:syntax_bound N=Q.out_bound (W.core P)) (table:syntax_table N=Q.out_original (W.core P))
 (mp:derives G (ArithmeticTypingOffsetSetup.conditions (W.core P))) (mn:derives G (conditions N))
 (ctx:derives G (ArithmeticFusedLookupRecovery.result (W.core P) n D))
 (typed:derives G (typing N n D (unary TVar a) A)):derives G (I.result P seed g n D (unary TVar a) A).
Proof.
 apply ArithmeticFusedResidualObservation.restrict,ArithmeticFusedGradedPaths.restrict,ArithmeticFusedScopedVariablePaths.valid;
 [exact mp|].
 eapply (ArithmeticFusedFutureLeaves.read G true N n D a A);[exact mn|exact typed|].
 intros H f mv i num info;rewrite ArithmeticFusedScopedVariable.value_ren,ArithmeticArgumentPruning.unary_rename.
 pose proof (mv _ mp) as mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm.
 pose proof (mv _ ctx) as cc;rewrite ArithmeticFusedLookupRecovery.result_ren in cc.
 eapply (ArithmeticFusedScopedVariable.pack _ _ _ _ _ _ (rename_term f a) i),ArithmeticFusedCapturedLeafPaths.index_witness;
 [exact mm|exact cc| | |exact (and_right _ _ _ info)].
 - cbn [rename_parameters map_parameters syntax_bound syntax_table] in num.
   rewrite size,table in num;exact num.
 - pose proof (and_left _ _ _ info) as lk;unfold lookup in lk;cbn [rename_parameters map_parameters syntax_bound syntax_table] in lk.
   rewrite size,table in lk;exact lk.
Defined.
End ArithmeticFusedIndexedLiftVariable.
Print Assumptions ArithmeticFusedIndexedLiftVariable.variable.
