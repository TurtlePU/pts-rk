(** Actual identity conclusion for each hereditary worker clause. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryIdentitySetup ArithmeticHereditaryIdentitySyntax ArithmeticHereditaryIdentityInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryIdentityOperations.

Module ArithmeticHereditaryIdentityRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryIdentitySetup.ArithmeticHereditaryIdentitySetup ArithmeticHereditaryIdentitySyntax.ArithmeticHereditaryIdentitySyntax ArithmeticHereditaryIdentityInvariant.ArithmeticHereditaryIdentityInvariant.
Import ArithmeticHereditaryIdentityOperations.ArithmeticHereditaryIdentityOperations.
Definition sort_result G P r n E a (HM:derives G (conditions P)) :
  derives G (replace_result P r n E (unary TSort a) (unary TSort a)).
Proof. apply imp_intro,imp_intro,eq_reflexivity. Defined.
Definition variable_result G P Q r n E a i u (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
  (HG:derives G (fact Q (Succ (worker_bound P)) (slot EnvGet) [E;i;u])) : derives G (replace_result P r n E (unary TVar a) u).
Proof.
  pose proof (original_fact G P Q EnvGet _ HR HG) as OG.
  apply imp_intro,imp_intro.
  eapply variable_lookup;[relax HM|apply here|relax OG|relax HN].
Defined.
Definition binder_result G P Q lam r n E a b a' b' F (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HA:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;n;E;a;a']))
  (HS:derives G (fact Q (Succ (worker_bound P)) (slot EnvShift) [E;F]))
  (HB:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;Succ n;binary GExtend F (unary TVar (nc 0));b;b'])) :
  derives G (replace_result P r n E (binary (tag (binder_kind lam)) a b) (binary (tag (binder_kind lam)) a' b')).
Proof.
  pose proof (replace_induction G P Q r n E a a' HR HA) as IA.
  pose proof (replace_induction G P Q r (Succ n) (binary GExtend F (unary TVar (nc 0))) b b' HR HB) as IB.
  pose proof (original_fact G P Q EnvShift _ HR HS) as OS.
  pose proof (reflects G _ _ (field_bound G Q (Succ (worker_bound P)) (slot Replace)
    [r;Succ n;binary GExtend F (unary TVar (nc 0));b;b'] 2 HB)) as LF.
  apply imp_intro,imp_intro.
  match goal with |-derives ?C _ =>
    assert (HN:derives C (And (normal P n a) (normal P (Succ n) b))) by
      (eapply binder_children;[relax HM|apply under,here]);
    assert (HE:derives C (variables P (binary GExtend F (unary TVar (nc 0))))) by
      (eapply lifted_variables;[relax HM|apply here|relax OS|relax LF]) end.
  apply binary_equal.
  - eapply replace_use;[relax IA|eapply and_left;exact HN|apply here].
  - eapply replace_use;[relax IB|eapply and_right;exact HN|exact HE].
Defined.
Definition application_result G P Q r n E f u f' u' v (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HF:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;n;E;f;f']))
  (HU:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;n;E;u;u']))
  (HA:derives G (fact Q (Succ (worker_bound P)) (slot Apply) [r;n;f';u';v])) : derives G (replace_result P r n E (binary TApp f u) v).
Proof.
  pose proof (replace_induction G P Q r n E f f' HR HF) as IF.
  pose proof (replace_induction G P Q r n E u u' HR HU) as IU.
  pose proof (apply_induction G P Q r n f' u' v HR HA) as IA.
  apply imp_intro,imp_intro.
  match goal with |-derives ?C _ =>
    assert (HN:derives C (And (atomic P n f) (normal P n u))) by
      (eapply application_children;[relax HM|apply under,here]);
    assert (EF:derives C (Eq f' f)) by
      (eapply replace_use;[relax IF|eapply atomic_normal;[relax HM|eapply and_left;exact HN]|apply here]);
    assert (EU:derives C (Eq u' u)) by
      (eapply replace_use;[relax IU|eapply and_right;exact HN|apply here]);
    assert (AF:derives C (atomic P n f')) by
      (eapply transport;[|eapply and_left;exact HN];split;[apply eq_reflexivity|split;[apply symmetry;exact EF|exact tt]]) end.
  eapply transitivity;[eapply apply_use;[relax IA|exact AF]|apply binary_equal;[exact EF|exact EU]].
Defined.
Definition neutral_result G P tg r n f u (HD:tg<>TLam) (HM:derives G (conditions P)) :
  derives G (apply_result P r n (unary tg f) u (binary TApp (unary tg f) u)).
Proof. apply imp_intro,eq_reflexivity. Defined.
Definition beta_result G P r n a t u v (HM:derives G (conditions P)) :
  derives G (apply_result P (Succ r) n (binary TLam a t) u v).
Proof. apply imp_intro,false_elim;eapply no_atomic_lambda;[relax HM|apply here]. Defined.
End ArithmeticHereditaryIdentityRules.
Print Assumptions ArithmeticHereditaryIdentityRules.binder_result.
Print Assumptions ArithmeticHereditaryIdentityRules.application_result.
Print Assumptions ArithmeticHereditaryIdentityRules.beta_result.
