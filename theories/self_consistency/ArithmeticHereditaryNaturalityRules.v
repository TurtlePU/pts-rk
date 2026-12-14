(** Each literal hereditary clause proves its joint naturality conclusion. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax ArithmeticHereditaryNaturalityInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNaturalityOperations ArithmeticHereditaryNaturalityMode ArithmeticHereditaryNaturalityBinder ArithmeticHereditaryNaturalityRanges.

Module ArithmeticHereditaryNaturalityRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.ArithmeticHereditaryNaturalitySyntax ArithmeticHereditaryNaturalityInvariant.ArithmeticHereditaryNaturalityInvariant.
Import ArithmeticHereditaryNaturalityOperations.ArithmeticHereditaryNaturalityOperations ArithmeticHereditaryNaturalityMode.ArithmeticHereditaryNaturalityMode ArithmeticHereditaryNaturalityBinder.ArithmeticHereditaryNaturalityBinder ArithmeticHereditaryNaturalityRanges.ArithmeticHereditaryNaturalityRanges.
Definition sort_result G P r n E a (HM:derives G (conditions P))
 (HS:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;unary TSort a])) :
 derives G (replace_result P r n E (unary TSort a) (unary TSort a)).
Proof. apply imp_intro,and_intro.
 - eapply mapped_sort_range;[apply under;exact HM|apply under;exact HS|apply here].
 - eapply aligned_sort_range;[apply under;exact HM|apply under;exact HS|apply here].
Defined.
Definition variable_result G P Q r n E a i u (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HG:derives G (fact Q (Succ (worker_bound P)) (slot EnvGet) [E;i;u])) : derives G (replace_result P r n E (unary TVar a) u).
Proof.
 pose proof (original_fact G P Q EnvGet _ HR HG) as OG.
 apply imp_intro,and_intro.
 - eapply mapped_variable_range;[apply under;exact HM|apply under;exact HN|apply under;exact OG].
 - eapply aligned_variable_range;[apply under;exact HM|apply under;exact HN|apply under;exact OG].
Defined.
Definition binder_result G P Q lam r n E a b a' b' F (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
 (HA:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;n;E;a;a']))
 (HS:derives G (fact Q (Succ (worker_bound P)) (slot EnvShift) [E;F]))
 (HB:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;Succ n;binary GExtend F (unary TVar (nc 0));b;b'])) :
 derives G (replace_result P r n E (binary (binder_tag lam) a b) (binary (binder_tag lam) a' b')).
Proof.
 pose proof (replace_induction G P Q r n E a a' HR HA) as IA.
 pose proof (replace_induction G P Q r (Succ n) (lifted F) b b' HR HB) as IB.
 pose proof (original_fact G P Q EnvShift _ HR HS) as OS.
 assert (BF:derives G (Le (lifted F) (worker_bound P))) by
  (apply reflects;exact (field_bound G Q (Succ (worker_bound P)) (slot Replace) [r;Succ n;lifted F;b;b'] 2 HB)).
 apply imp_intro,and_intro.
 - eapply mapped_binder_range;[apply under;exact HM|apply under;exact IA|apply under;exact OS|apply under;exact IB|apply here|apply under;exact BF].
 - eapply aligned_binder_range;[apply under;exact HM|apply under;exact IA|apply under;exact OS|apply under;exact IB|apply here|apply under;exact BF].
Defined.
Definition application_result G P Q r n E f u f' u' v (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
 (HF:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;n;E;f;f']))
 (HU:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;n;E;u;u']))
 (HA:derives G (fact Q (Succ (worker_bound P)) (slot Apply) [r;n;f';u';v])) : derives G (replace_result P r n E (binary TApp f u) v).
Proof.
 pose proof (replace_induction G P Q r n E f f' HR HF) as IF.
 pose proof (replace_induction G P Q r n E u u' HR HU) as IU.
 pose proof (apply_induction G P Q r n f' u' v HR HA) as IA.
 assert (BF:derives G (Le f' (worker_bound P))) by (apply reflects;exact (field_bound G Q _ (slot Replace) [r;n;E;f;f'] 4 HF)).
 assert (BU:derives G (Le u' (worker_bound P))) by (apply reflects;exact (field_bound G Q _ (slot Replace) [r;n;E;u;u'] 4 HU)).
 apply imp_intro,and_intro.
 - eapply mapped_application_range;[apply under;exact HM|apply under;exact IF|apply under;exact IU|apply under;exact IA|apply under;exact BF|apply under;exact BU|apply here].
 - eapply aligned_application_range;[apply under;exact HM|apply under;exact IF|apply under;exact IU|apply under;exact IA|apply under;exact BF|apply under;exact BU|apply here].
Defined.
Definition neutral_result G P tg r n f u (HD:tg<>TLam) (HM:derives G (conditions P)) :
 derives G (apply_result P r n (unary tg f) u (binary TApp (unary tg f) u)).
Proof. apply imp_intro;eapply neutral_range;[exact HD|apply under;exact HM|apply here]. Defined.
Definition beta_result G P Q r n a t u v (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
 (HS:derives G (fact Q (Succ (worker_bound P)) (slot SubstituteForm) [r;Zero;n;t;u;v])) :
 derives G (apply_result P (Succ r) n (binary TLam a t) u v).
Proof.
 pose proof (substitute_induction G P Q r Zero n t u v HR HS) as IH.
 apply imp_intro;eapply beta_range;[apply under;exact HM|apply under;exact IH|apply here].
Defined.
Definition substitution_result G P Q r m n t u v E (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
 (HP:derives G (fact Q (Succ (worker_bound P)) (slot Push) [m;n;u;E]))
 (HRP:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;Add m n;E;t;v])) : derives G (substitute_result P r m n t u v).
Proof.
 pose proof (original_fact G P Q Push _ HR HP) as OP.
 pose proof (replace_induction G P Q r (Add m n) E t v HR HRP) as IH.
 apply imp_intro;eapply substitution_range;[apply under;exact HM|apply under;exact OP|apply under;exact IH|apply here].
Defined.
End ArithmeticHereditaryNaturalityRules.
Print Assumptions ArithmeticHereditaryNaturalityRules.binder_result.
Print Assumptions ArithmeticHereditaryNaturalityRules.beta_result.
Print Assumptions ArithmeticHereditaryNaturalityRules.substitution_result.
