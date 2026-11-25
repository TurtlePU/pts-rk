(** Recover lookup scopes from ORIGINAL typing in a paid observer. A finite
    typing table need not reconstruct Context in its smaller syntax table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDiscreteOrder ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingContext ArithmeticTypingScopes ArithmeticWellFormedScope
 ArithmeticScopeCarrier ArithmeticLookupScope ArithmeticModelCarrier ArithmeticOriginalModelExistence ArithmeticFusedFutureSourceReserve
 ArithmeticOffsetIdentityBudget ArithmeticFusedRankOneReplaySyntax ArithmeticFusedAtomicAppendBudget ArithmeticScopePolynomialRecovery
 ArithmeticFusedZeroSelection ArithmeticScopeModelRecovery ArithmeticFusedMixedTelescope.
Module ArithmeticFusedLookupScopes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition scope:=ArithmeticFusedMixedTelescope.lookup_scope.
Definition point:=ArithmeticFusedMixedTelescope.lookup_point.
Definition all:=ArithmeticFusedMixedTelescope.lookup_scopes.
Definition point_ren:=ArithmeticFusedMixedTelescope.lookup_point_ren.
Definition point_sub:=ArithmeticFusedMixedTelescope.lookup_point_sub.
Definition all_ren:=ArithmeticFusedMixedTelescope.lookup_scopes_ren.
Definition all_sub:=ArithmeticFusedMixedTelescope.lookup_scopes_sub.
Definition all_bounded:=ArithmeticFusedMixedTelescope.lookup_scopes_bounded.
Definition use:=ArithmeticFusedMixedTelescope.lookup_scope_use.
Local Abbreviation seed:=ArithmeticFusedFutureSourceReserve.bound.
Definition price G O m (PA:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) m)):
 derives G (Le (ArithmeticScopeCarrier.scope_limit (seed O)) (ArithmeticFusedRankOneReplaySyntax.cost m)).
Proof.
 assert (BM:derives G (Le (seed O) (ArithmeticFusedRankOneReplaySyntax.visible m))).
 { eapply transitive;[apply ArithmeticOffsetIdentityBudget.seed_price|eapply transitive;[exact PA|apply ArithmeticFusedAtomicAppendBudget.visible]]. }
 eapply transitive;[eapply ArithmeticScopeCarrier.field_limit;exact BM|].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 unfold ArithmeticFusedRankOneReplaySyntax.cost;ArithmeticFusedZeroSelection.pick.
Defined.
Definition lookup G O K R n C t T i B (MO:derives G (conditions O)) (MK:derives G (conditions K))
 (MR:derives G (ArithmeticCheckerFacts.model (seed O) R (Succ (seed O))))
 (CAP:derives G (Le (ArithmeticScopeCarrier.scope_limit (seed O)) (syntax_bound K)))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O n C t T))
 (LK:derives G (ArithmeticTypedEnvironmentSyntax.lookup O C i B)):derives G (scope K n B).
Proof.
 pose proof (ArithmeticTypingContext.typing_context G _ _ _ _ n C t T (normal_model G O MO) TY) as WF.
 assert (CX:derives G (ArithmeticCheckerFacts.fact R (Succ (seed O)) ArithmeticCheckerProgram.Context [n;C])).
 { eapply ArithmeticWellFormedScope.context_scope;
   [apply ArithmeticFusedFutureSourceReserve.syntax|eapply ArithmeticTypingScopes.declaration_capacity;apply ArithmeticFusedFutureSourceReserve.scope|
   exact (original_model G O MO)|exact MR|exact (normal_model G O MO)|exact WF|
   eapply ArithmeticTypingScopes.context_head;[apply ArithmeticFusedFutureSourceReserve.scope|exact WF]]. }
 eapply (ArithmeticLookupScope.scope_lookup G (seed O) (syntax_bound K) R (syntax_table K) n C i B);
 [exact CAP|exact MR|exact (original_model G K MK)|exact CX|].
 eapply ArithmeticModelCarrier.original_fact;[apply ArithmeticFusedFutureSourceReserve.syntax|exact (original_model G O MO)|exact MR|exact LK].
Defined.
Definition from_model G O K R n C t T (MO:derives G (conditions O)) (MK:derives G (conditions K))
 (MR:derives G (ArithmeticCheckerFacts.model (seed O) R (Succ (seed O))))
 (CAP:derives G (Le (ArithmeticScopeCarrier.scope_limit (seed O)) (syntax_bound K)))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O n C t T)):
 derives G (all O K n C).
Proof.
 pose proof (push 2 (syntax_bound O) G _ MO) as PO;unfold raise in PO;rewrite conditions_rename in PO.
 pose proof (push 2 (syntax_bound O) G _ MK) as PK;unfold raise in PK;rewrite conditions_rename in PK.
 pose proof (push 2 (syntax_bound O) G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename,ArithmeticFusedFutureSourceReserve.bound_ren in PR.
 pose proof (push 2 (syntax_bound O) G _ CAP) as PC;unfold raise in PC;cbn [rename_formula] in PC;
 rewrite ArithmeticScopeCarrier.scope_limit_rename,ArithmeticFusedFutureSourceReserve.bound_ren in PC.
 pose proof (push 2 (syntax_bound O) G _ TY) as PT;unfold raise in PT;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in PT.
 apply introduce,imp_intro.
 eapply (lookup _ (up_parameters 2 O) (up_parameters 2 K) (up 2 R) (up 2 n) (up 2 C) (up 2 t) (up 2 T) (Var 1) (Var 0));
 [apply under;exact PO|apply under;exact PK|apply under;exact PR|apply under;exact PC|apply under;exact PT|apply here].
Defined.
Definition of_typing G O K m n C t T (MO:derives G (conditions O)) (MK:derives G (conditions K))
 (PA:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) m))
 (COST:derives G (Le (ArithmeticFusedRankOneReplaySyntax.cost m) (syntax_bound K)))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O n C t T)):
 derives G (all O K n C).
Proof.
 pose proof (renaming _ _ Datatypes.S MO) as PO;rewrite conditions_rename in PO.
 pose proof (renaming _ _ Datatypes.S MK) as PK;rewrite conditions_rename in PK.
 pose proof (renaming _ _ Datatypes.S TY) as PT;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in PT.
 pose proof (renaming _ _ Datatypes.S (transitive G _ _ _ (price G O m PA) COST)) as PC;cbn [rename_formula] in PC;
 rewrite ArithmeticScopeCarrier.scope_limit_rename,ArithmeticFusedFutureSourceReserve.bound_ren in PC.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (seed O) (Succ (seed O)))|].
 unfold shift_formula;rewrite all_ren.
 eapply (from_model _ (rename_parameters Datatypes.S O) (rename_parameters Datatypes.S K) (Var 0)
 (shift_term n) (shift_term C) (shift_term t) (shift_term T));
 [apply under;exact PO|apply under;exact PK|unfold shift_term;rewrite <-ArithmeticFusedFutureSourceReserve.bound_ren;eapply and_right;apply here|
 apply under;exact PC|apply under;exact PT].
Defined.
End ArithmeticFusedLookupScopes.
Print Assumptions ArithmeticFusedLookupScopes.price.
Print Assumptions ArithmeticFusedLookupScopes.lookup.
Print Assumptions ArithmeticFusedLookupScopes.of_typing.
