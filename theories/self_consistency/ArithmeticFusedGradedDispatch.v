(** Literal normalized rule dispatch on the shorter source pool.  The
    product, lambda and application callbacks see the same least table
    as the strict child call.  All other clauses are discharged here. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticDomainSyntax ArithmeticInductionSyntax ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticClauseAssignments
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticHornProofs ArithmeticCheckerProgram ArithmeticNormalizedProgram
 ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingLeafSteps
 ArithmeticFiniteLeastRelation ArithmeticPositiveMonotonicity ArithmeticPositiveClosureSyntax ArithmeticHornClosureLaws
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax
 ArithmeticTypedFamilyInvariant ArithmeticTypedFamilyClosure ArithmeticFusedTypingClosure ArithmeticTypingRowDescent
 ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFamilyInduction
 ArithmeticFusedGradedFamily ArithmeticFusedSourceRange ArithmeticFusedGradedSource ArithmeticFusedResidualVariable ArithmeticFusedStagedDispatch.
Module ArithmeticFusedGradedDispatch.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax.ArithmeticRelativeInstanceSyntax.
Module F:=ArithmeticFusedFutureFrameFamily.ArithmeticFusedFutureFrameFamily.
Module H:=ArithmeticFusedGradedFamily.ArithmeticFusedGradedFamily.
Module I:=ArithmeticTypedFamilyInvariant.ArithmeticTypedFamilyInvariant.
Module C:=ArithmeticTypedFamilyClosure.ArithmeticTypedFamilyClosure.
Module D:=ArithmeticFusedFutureFamilyInduction.ArithmeticFusedFutureFamilyInduction.
Module R:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Module S0:=ArithmeticFusedGradedSource.ArithmeticFusedGradedSource.
Local Abbreviation window:=ArithmeticFusedSourceRange.window.
Local Abbreviation reserve:=ArithmeticFusedSourceRange.reserve.
Local Abbreviation rn:=rename_term.
Local Abbreviation O P:=(F.origin P).
Local Abbreviation N P:=(R.carrier (O P)).
Local Abbreviation env P seed e g:=(H.Family (window P e) seed g).
Local Abbreviation move G J f:=(forall X,derives G X->derives J (rename_formula f X)).

Definition window_ready G P e (ready:D.ready G P):D.ready G (window P e).
Proof. destruct ready;eapply D.Ready;eassumption. Defined.
Definition leaf_spec G P seed g k C0 kind code A (ready:D.ready G P)
 (ty:derives G (ArithmeticTypedEnvironmentSyntax.typing (O P) k C0 (unary (ArithmeticTypingLeafSteps.tag kind) code) A)):
 derives G (H.spec (H.Family P seed g) k C0 (unary (ArithmeticTypingLeafSteps.tag kind) code) A).
Proof. destruct ready;eapply ArithmeticFusedResidualVariable.leaf;eassumption. Defined.


Module Shared:=ArithmeticFusedStagedDispatch.ArithmeticFusedStagedDispatch.
Definition methods : Shared.methods S0.observation.
Proof.
 refine {|Shared.ready_in:=fun G P _=>D.ready G P|}.
 - intros G P data known;exact known.
 - intros G J f P data mv known;exact (D.transport G J f mv P known).
 - intros G P data e known;exact (window_ready G P e known).
 - exact leaf_spec.
Defined.

Definition asked := Shared.asked S0.observation.
Definition asked_ren := Shared.asked_ren S0.observation.
Definition demand_ren := Shared.demand_ren S0.observation.
Definition support_ren := Shared.support_ren S0.observation.
Definition row_ren := Shared.row_ren S0.observation.
Definition rows_ren := Shared.rows_ren S0.observation.
Definition leaf_branch := Shared.leaf_branch S0.observation methods.
Definition simple := Shared.simple S0.observation methods.
Definition actual := Shared.actual S0.observation methods.
Definition structural := Shared.structural S0.observation methods.
Definition critical := Shared.critical S0.observation methods.
Definition frame_comp := Shared.frame_comp.
Definition carry_critical := Shared.carry_critical S0.observation methods.
Definition stage := Shared.stage S0.observation methods.
Definition Stage := Shared.Stage S0.observation methods.
Definition ready := Shared.ready S0.observation methods.
Definition cases := Shared.cases S0.observation methods.
Definition height := Shared.height S0.observation methods.
Definition previous := Shared.previous S0.observation methods.
Definition carry := Shared.carry S0.observation methods.
Definition here_critical := Shared.here_critical S0.observation methods.
Definition literal := Shared.literal S0.observation methods.
Definition support := Shared.support S0.observation methods.
Definition dispatch := Shared.dispatch S0.observation methods.
Definition original_typing := Shared.original_typing S0.observation methods.
Arguments ready {G P seed M b j} _.
Arguments cases {G P seed M b j} _.
Arguments height {G P seed M b j} _.
Arguments previous {G P seed M b j} _.
End ArithmeticFusedGradedDispatch.
Print Assumptions ArithmeticFusedGradedDispatch.actual.
Print Assumptions ArithmeticFusedGradedDispatch.dispatch.
Print Assumptions ArithmeticFusedGradedDispatch.original_typing.
