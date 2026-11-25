(** The strict operand's selected result types the same compact pair named
    by the caller. This is the typing needed when adding its stored value. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryFunctionality ArithmeticWorkerConstructionSetup
 ArithmeticFusedBinderAssembly ArithmeticTypedEnvironmentSyntax ArithmeticFusedResidualResult ArithmeticFactTransport
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureGuardedWorld ArithmeticFusedMemoryResult
 ArithmeticFusedFutureFrameEntries ArithmeticFusedMemoryPremise ArithmeticFusedFutureWindow ArithmeticFusedEnvironmentWidth
 ArithmeticFusedApplicationRange ArithmeticFusedFutureGuardedFrame ArithmeticFusedTerminalReserve.
Module ArithmeticFusedPrepaidArgument.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module E:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module F:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K L:=(ArithmeticWorkerConstructionSetup.source (E.construction L)).
Local Abbreviation rr L t u:=(replaced (K L) (Succ Zero) (E.depth L) (E.env L) t u).

Definition point G L W seed g t A x B u V (model:derives G (conditions (K L)))
 (subj:derives G (rr L t u)) (class:derives G (rr L A V))
 (result:derives G (ArithmeticFusedResidualResult.point L W seed g t A x B)):
 derives G (typing (E.target L) (E.depth L) (E.context L) u V).
Proof.
 pose proof (ArithmeticFusedBinderAssembly.functional G (K L) model) as functional.
 pose proof (and_left _ _ _ result) as joined.
 pose proof (and_right _ _ _ joined) as anchored.
 pose proof (ArithmeticHereditaryFunctionality.replace_unique G (ArithmeticFusedBinderAssembly.worker (K L))
    (Succ Zero) (E.depth L) (E.env L) t x u functional (and_left _ _ _ (and_left _ _ _ anchored)) subj) as eu.
 pose proof (ArithmeticHereditaryFunctionality.replace_unique G (ArithmeticFusedBinderAssembly.worker (K L))
    (Succ Zero) (E.depth L) (E.env L) A B V functional (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ anchored))) class) as ev.
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ joined))))].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact eu|split;[exact ev|exact tt]]]].
Defined.

Definition result G orig P tick L W b seed g t A u V (model:derives G (conditions (K L)))
 (subj:derives G (rr L t u)) (class:derives G (rr L A V))
 (h:derives G (ArithmeticFusedMemoryResult.result orig P tick L W b seed g t A)):
 derives G (typing (E.target L) (E.depth L) (E.context L) u V).
Proof.
 pose proof (push 2 b G _ model) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 2 b G _ subj) as tt0;pose proof (push 2 b G _ class) as aa;unfold raise in tt0,aa;rewrite replaced_rename in tt0,aa.
 eapply ArithmeticFusedMemoryResult.eliminate;[|exact h];unfold raise;rewrite typing_rename.
 eapply (point _ (E.lift 2 L) (ArithmeticFusedFutureGuardedWorld.up0 2 W) (up 2 seed) (up 2 g)
 (up 2 t) (up 2 A) (Var 1) (Var 0));[apply under;exact mm|apply under;exact tt0|apply under;exact aa|eapply and_left;apply here].
Defined.

Definition selected G orig s v h seed g f B t A u V (model:derives G (conditions (K (F.local s v))))
 (subj:derives G (rr (F.local s v) t u)) (class:derives G (rr (F.local s v) A V))
 (pair:derives G (ArithmeticFusedMemoryPremise.answer orig s v h seed g f B t A)):
 derives G (typing (F.interpretation s) (F.depth v) (F.context v) u V).
Proof.
 pose (cap:=ArithmeticFusedApplicationRange.capacity s).
 pose proof (push 1 cap G _ model) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 1 cap G _ subj) as ss;pose proof (push 1 cap G _ class) as cc;unfold raise in ss,cc;rewrite replaced_rename in ss,cc.
 eapply (eliminate 1 cap);[|exact pair]. unfold raise;rewrite typing_rename,F.interp_ren.
 pose (ns:=F.move_setup Datatypes.S s). pose (nv:=ArithmeticFusedFutureWindow.narrow (F.move_frame Datatypes.S v) (shift_term h) (Var 0)).
 eapply (result _ (rename_parameters Datatypes.S orig) (F.source ns) (F.tick nv) (F.local ns nv)
   (ArithmeticFusedFutureGuardedFrame.worlds ns nv) (ArithmeticFusedEnvironmentWidth.limit (F.bound ns))
   (shift_term seed) (shift_term g) (shift_term t) (shift_term A) (shift_term u) (shift_term V));[apply under;exact mm|apply under;exact ss|apply under;exact cc|do 2 eapply and_right;apply here].
Defined.
End ArithmeticFusedPrepaidArgument.
Print Assumptions ArithmeticFusedPrepaidArgument.selected.
