(** Recover the source-worker price and both ordinary insertion scopes of a named strict result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryFunctionality ArithmeticWorkerConstructionSetup
 ArithmeticFusedBinderAssembly ArithmeticTypedEnvironmentSyntax ArithmeticFusedResidualResult ArithmeticFactTransport
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureGuardedWorld ArithmeticFusedMemoryResult
 ArithmeticFusedFutureFrameEntries ArithmeticFusedMemoryPremise ArithmeticFusedFutureWindow ArithmeticFusedEnvironmentWidth
 ArithmeticFusedApplicationRange ArithmeticFusedFutureGuardedFrame ArithmeticFusedTerminalReserve ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetOrigin ArithmeticFusedFutureFamilyContext ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticTypingRowDescent ArithmeticPositiveMonotonicity ArithmeticFusedGradedCaptureBody ArithmeticFusedPhysicalPrices
 ArithmeticFusedComputedArgument ArithmeticFusedFutureSourceNormality ArithmeticFusedFutureTypingDepth ArithmeticFusedRankOneReplaySyntax.
Module ArithmeticFusedPrepaidSlotScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module E:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module F:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K L:=(ArithmeticWorkerConstructionSetup.source (E.construction L)).
Local Abbreviation rr L t u:=(replaced (K L) (Succ Zero) (E.depth L) (E.env L) t u).

Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope.
Definition pair P n u V:=And (sc P n u) (sc P n V).
Lemma pair_ren P n u V f:rename_formula f (pair P n u V)=pair (ArithmeticTypingOffsetParameters.rename_parameters f P)
 (rename_term f n) (rename_term f u) (rename_term f V).
Proof. unfold pair;cbn [rename_formula];rewrite !ArithmeticTypingOffsetOrigin.type_scope_rename;reflexivity. Qed.

Definition point G L W seed g t A x B u V (model:derives G (conditions (K L)))
 (subj:derives G (rr L t u)) (class:derives G (rr L A V))
 (result:derives G (ArithmeticFusedResidualResult.point L W seed g t A x B)):
 derives G (pair (E.prefixes L) (E.depth L) u V).
Proof.
 pose proof (ArithmeticFusedBinderAssembly.functional G (K L) model) as functional.
 pose proof (and_left _ _ _ result) as joined.
 pose proof (and_right _ _ _ joined) as anchored.
 pose proof (ArithmeticHereditaryFunctionality.replace_unique G (ArithmeticFusedBinderAssembly.worker (K L))
    (Succ Zero) (E.depth L) (E.env L) t x u functional (and_left _ _ _ (and_left _ _ _ anchored)) subj) as eu.
 pose proof (ArithmeticHereditaryFunctionality.replace_unique G (ArithmeticFusedBinderAssembly.worker (K L))
    (Succ Zero) (E.depth L) (E.env L) A B V functional (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ anchored))) class) as ev.
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_left _ _ _ anchored))].
   split;[apply eq_reflexivity|split;[exact eu|exact tt]].
 - eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ anchored)))].
   split;[apply eq_reflexivity|split;[exact ev|exact tt]].
Defined.

Definition result G orig P tick L W b seed g t A u V (model:derives G (conditions (K L)))
 (subj:derives G (rr L t u)) (class:derives G (rr L A V))
 (h:derives G (ArithmeticFusedMemoryResult.result orig P tick L W b seed g t A)):
 derives G (pair (E.prefixes L) (E.depth L) u V).
Proof.
 pose proof (push 2 b G _ model) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 2 b G _ subj) as tt0;pose proof (push 2 b G _ class) as aa;unfold raise in tt0,aa;rewrite replaced_rename in tt0,aa.
 eapply ArithmeticFusedMemoryResult.eliminate;[|exact h];unfold raise;rewrite pair_ren.
 eapply (point _ (E.lift 2 L) (ArithmeticFusedFutureGuardedWorld.up0 2 W) (up 2 seed) (up 2 g)
 (up 2 t) (up 2 A) (Var 1) (Var 0));[apply under;exact mm|apply under;exact tt0|apply under;exact aa|eapply and_left;apply here].
Defined.

Definition scopes G orig s v h seed g f B t A u V (model:derives G (conditions (K (F.local s v))))
 (subj:derives G (rr (F.local s v) t u)) (class:derives G (rr (F.local s v) A V))
 (purchased:derives G (ArithmeticFusedMemoryPremise.answer orig s v h seed g f B t A)):
 derives G (pair (F.target s) (F.depth v) u V).
Proof.
 pose (cap:=ArithmeticFusedApplicationRange.capacity s).
 pose proof (push 1 cap G _ model) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 1 cap G _ subj) as ss;pose proof (push 1 cap G _ class) as cc;unfold raise in ss,cc;rewrite replaced_rename in ss,cc.
 eapply (eliminate 1 cap);[|exact purchased]. unfold raise;rewrite pair_ren,F.target_ren.
 pose (ns:=F.move_setup Datatypes.S s). pose (nv:=ArithmeticFusedFutureWindow.narrow (F.move_frame Datatypes.S v) (shift_term h) (Var 0)).
 eapply (result _ (rename_parameters Datatypes.S orig) (F.source ns) (F.tick nv) (F.local ns nv)
   (ArithmeticFusedFutureGuardedFrame.worlds ns nv) (ArithmeticFusedEnvironmentWidth.limit (F.bound ns))
   (shift_term seed) (shift_term g) (shift_term t) (shift_term A) (shift_term u) (shift_term V));[apply under;exact mm|apply under;exact ss|apply under;exact cc|do 2 eapply and_right;apply here].
Defined.

Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module R:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Local Abbreviation strict_row O Lt k D t A:=(ArithmeticCheckerFacts.fact Lt (R.carrier O)
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;D;t;A]).
Import ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Definition size_from_row G s v w Z j T Lt t A u (ready:C.ready G s v w Z)
 (rows:derives G (R.state (origin s) j T Lt))
 (argument:derives G (strict_row (origin s) Lt (arity v) (domain v) t A))
 (subj:derives G (rr (local s v) t u)):
 derives G (Le u (ArithmeticFusedRankOneReplaySyntax.sibling (bound s))).
Proof.
 pose proof (C.facts ready C.OriginModel) as mo;pose proof (C.facts ready C.Started) as started.
   assert (orig:derives G (typing (origin s) (arity v) (domain v) t A)).
   { apply and_intro;[exact (and_left _ _ _ argument)|].
     eapply ArithmeticPositiveMonotonicity.use_included;[exact (ArithmeticTypingRowDescent.original_rows G _ _ _ _ mo rows)|
       exact (and_left _ _ _ argument)|exact (and_right _ _ _ argument)]. }
   pose proof (ArithmeticFusedFutureSourceNormality.original G s v _ _ mo started orig) as reserved.
   pose proof (ArithmeticFusedFutureTypingDepth.original_fact G s v _ _ started reserved) as ty.
   pose proof (ArithmeticFusedGradedCaptureBody.initial G s v w Z ready) as initial.
   eapply and_left;exact (ArithmeticFusedComputedArgument.value G (local s v) t u initial
     (and_intro _ _ _ (ArithmeticFusedPhysicalPrices.source_bound G s v w Z ready t A 2 ty)
       (and_left _ _ _ (ArithmeticFusedPhysicalPrices.source_scopes G s v w Z ready t A ty))) subj).
Defined.
End ArithmeticFusedPrepaidSlotScope.
Print Assumptions ArithmeticFusedPrepaidSlotScope.scopes.
Print Assumptions ArithmeticFusedPrepaidSlotScope.size_from_row.
