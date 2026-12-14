(** Actual functionality conclusion for each hereditary worker clause. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionSyntax ArithmeticHereditaryFunctionInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryFunctionLeaves ArithmeticHereditaryFunctionBinder ArithmeticHereditaryFunctionApplication ArithmeticHereditaryFunctionSubstitution.

Module ArithmeticHereditaryFunctionRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryFunctionSetup.ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionSyntax.ArithmeticHereditaryFunctionSyntax ArithmeticHereditaryFunctionInvariant.ArithmeticHereditaryFunctionInvariant.
Import ArithmeticHereditaryFunctionLeaves.ArithmeticHereditaryFunctionLeaves ArithmeticHereditaryFunctionBinder.ArithmeticHereditaryFunctionBinder ArithmeticHereditaryFunctionApplication.ArithmeticHereditaryFunctionApplication ArithmeticHereditaryFunctionSubstitution.ArithmeticHereditaryFunctionSubstitution.
Definition sort_result G P r n E a (HM:derives G (conditions P)) :
  derives G (replace_result P r n E (unary TSort a) (unary TSort a)).
Proof.
  pose proof (push 1 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  unfold replace_result,shift_term;rewrite !unary_rename;apply all_intro,imp_intro,imp_intro.
  eapply (sort_value _ (up_parameters 1 P));[relax PM|apply here].
Defined.
Definition variable_result G P Q r n E a i u (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
  (HG:derives G (fact Q (Succ (worker_bound P)) (slot EnvGet) [E;i;u])) : derives G (replace_result P r n E (unary TVar a) u).
Proof.
  pose proof (original_fact G P Q EnvGet _ HR HG) as OG.
  pose proof (push 1 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 1 (worker_bound P) G _ HN) as PN;unfold raise in PN;rewrite fact_rename in PN;cbn [map] in PN.
  pose proof (push 1 (worker_bound P) G _ OG) as PG;unfold raise in PG;rewrite fact_rename in PG;cbn [map] in PG.
  unfold replace_result,shift_term;rewrite unary_rename;apply all_intro,imp_intro,imp_intro.
  eapply (variable_value _ (up_parameters 1 P));[relax PM|relax PN|relax PG|apply here].
Defined.
Definition binder_result G P Q lam r n E a b a' b' F (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HA:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;n;E;a;a']))
  (HS:derives G (fact Q (Succ (worker_bound P)) (slot EnvShift) [E;F]))
  (HB:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;Succ n;binary GExtend F (unary TVar (nc 0));b;b'])) :
  derives G (replace_result P r n E (binary (binder_tag lam) a b) (binary (binder_tag lam) a' b')).
Proof.
  pose proof (replace_induction G P Q r n E a a' HR HA) as IA.
  pose proof (replace_induction G P Q r (Succ n) (binary GExtend F (unary TVar (nc 0))) b b' HR HB) as IB.
  pose proof (original_fact G P Q EnvShift _ HR HS) as OS.
  pose proof (push 1 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 1 (worker_bound P) G _ IA) as PA;unfold raise in PA;rewrite replace_result_rename in PA.
  pose proof (push 1 (worker_bound P) G _ OS) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map] in PS.
  pose proof (push 1 (worker_bound P) G _ IB) as PB;unfold raise in PB;rewrite replace_result_rename,binary_rename,unary_rename in PB;cbn [rename_term] in PB.
  unfold replace_result,shift_term;rewrite !binary_rename;apply all_intro,imp_intro,imp_intro.
  eapply (binder_value _ (up_parameters 1 P));[relax PM|relax PA|relax PS|relax PB|apply here].
Defined.
Definition application_result G P Q r n E f u f' u' v (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HF:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;n;E;f;f']))
  (HU:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;n;E;u;u']))
  (HA:derives G (fact Q (Succ (worker_bound P)) (slot Apply) [r;n;f';u';v])) : derives G (replace_result P r n E (binary TApp f u) v).
Proof.
  pose proof (replace_induction G P Q r n E f f' HR HF) as IF.
  pose proof (replace_induction G P Q r n E u u' HR HU) as IU.
  pose proof (apply_induction G P Q r n f' u' v HR HA) as IA.
  pose proof (push 1 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 1 (worker_bound P) G _ IF) as PF;unfold raise in PF;rewrite replace_result_rename in PF.
  pose proof (push 1 (worker_bound P) G _ IU) as PU;unfold raise in PU;rewrite replace_result_rename in PU.
  pose proof (push 1 (worker_bound P) G _ IA) as PA;unfold raise in PA;rewrite apply_result_rename in PA.
  unfold replace_result,shift_term;rewrite binary_rename;apply all_intro,imp_intro,imp_intro.
  eapply (application_value _ (up_parameters 1 P));[relax PM|relax PF|relax PU|relax PA|apply here].
Defined.
Definition neutral_result G P tg r n f u (HD:tg<>TLam) (HM:derives G (conditions P)) :
  derives G (apply_result P r n (unary tg f) u (binary TApp (unary tg f) u)).
Proof.
  pose proof (push 1 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  unfold apply_result,shift_term;rewrite binary_rename,!unary_rename;apply all_intro,imp_intro,imp_intro.
  eapply (neutral_value _ (up_parameters 1 P));[exact HD|relax PM|apply here].
Defined.
Definition beta_result G P Q r n a t u v (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HS:derives G (fact Q (Succ (worker_bound P)) (slot SubstituteForm) [r;Zero;n;t;u;v])) :
  derives G (apply_result P (Succ r) n (binary TLam a t) u v).
Proof.
  pose proof (substitute_induction G P Q r Zero n t u v HR HS) as IH.
  pose proof (push 1 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 1 (worker_bound P) G _ IH) as PI;unfold raise in PI;rewrite substitute_result_rename in PI;cbn [rename_term] in PI.
  unfold apply_result,shift_term;rewrite binary_rename;apply all_intro,imp_intro,imp_intro.
  eapply (beta_value _ (up_parameters 1 P));[relax PM|relax PI|apply here].
Defined.
Definition substitution_result G P Q r m n t u v E (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HP:derives G (fact Q (Succ (worker_bound P)) (slot Push) [m;n;u;E]))
  (HRP:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;Add m n;E;t;v])) : derives G (substitute_result P r m n t u v).
Proof.
  pose proof (original_fact G P Q Push _ HR HP) as OP.
  pose proof (replace_induction G P Q r (Add m n) E t v HR HRP) as IH.
  pose proof (push 1 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 1 (worker_bound P) G _ OP) as PP;unfold raise in PP;rewrite fact_rename in PP;cbn [map] in PP.
  pose proof (push 1 (worker_bound P) G _ IH) as PI;unfold raise in PI;rewrite replace_result_rename in PI;cbn [rename_term] in PI.
  unfold substitute_result;apply all_intro,imp_intro,imp_intro.
  eapply (substitution_value _ (up_parameters 1 P));[relax PM|relax PP|relax PI|apply here].
Defined.
End ArithmeticHereditaryFunctionRules.
Print Assumptions ArithmeticHereditaryFunctionRules.binder_result.
Print Assumptions ArithmeticHereditaryFunctionRules.beta_result.
Print Assumptions ArithmeticHereditaryFunctionRules.substitution_result.
