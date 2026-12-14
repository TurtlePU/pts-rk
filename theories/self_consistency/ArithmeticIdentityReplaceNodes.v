(** Actual identity replacement under both binders and at applications. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning
  ArithmeticNormalizedProgram ArithmeticNormalViews ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors
  ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticIdentityReplaceOperations ArithmeticIdentityLiftConstruction ArithmeticAtomicApplyConstruction.
Module ArithmeticIdentityReplaceNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticIdentityReplaceSetup.ArithmeticIdentityReplaceSetup
  ArithmeticIdentityReplaceSyntax.ArithmeticIdentityReplaceSyntax ArithmeticIdentityReplaceOperations.ArithmeticIdentityReplaceOperations.
Definition binder_kind (lam:bool):=if lam then LamNode else PiNode.
Definition children G lam P n a b (HM:derives G (conditions P))
  (HN:derives G (normal lam P n (binary (tag (binder_kind lam)) a b))) :
  derives G (And (normal true P n a) (normal true P (Succ n) b)).
Proof. destruct lam;[exact (ArithmeticNormalViews.node_children G LamNode _ _ _ _ _ n a b (normal_model G P HM) HN)|
  exact (ArithmeticNormalViews.node_children G PiNode _ _ _ _ _ n a b (normal_model G P HM) HN)]. Defined.
Definition binder_constructor G lam P r n E a b F (HM:derives G (conditions P))
  (HA:derives G (result P r n E a))
  (HS:derives G (ArithmeticHereditaryFacts.fact (worker_table P) (Succ (worker_bound P)) ArithmeticHereditaryProgram.EnvShift [E;F]))
  (HB:derives G (result P r (Succ n) (binary GExtend F (unary TVar Zero)) b))
  (HC:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
    [r;n;E;binary (tag (binder_kind lam)) a b;binary (tag (binder_kind lam)) a b]) (worker_bound P))) :
  derives G (result P r n E (binary (tag (binder_kind lam)) a b)).
Proof. destruct lam;[eapply ArithmeticHereditaryConstructors.replace_lambda|eapply ArithmeticHereditaryConstructors.replace_product];
  first [exact (worker_model G P HM)|exact HA|exact HS|exact HB|exact HC]. Defined.
Definition binder_value G lam P r n E a b (HM:derives G (conditions P)) (HR:derives G (Le r (syntax_bound P)))
  (HP:derives G (before (property P) (binary (tag (binder_kind lam)) a b)))
  (HN:derives G (normal lam P n (binary (tag (binder_kind lam)) a b))) (HI:derives G (identity P n E)) :
  derives G (result P r n E (binary (tag (binder_kind lam)) a b)).
Proof.
  pose proof (children G lam P n a b HM HN) as CN.
  pose proof (use_at G true P r n E a HM
    (prior_value G true P _ a HP (first_bound G (tag (binder_kind lam)) a b)) HR (and_left _ _ _ CN) HI) as RA.
  pose proof (prior_value G true P _ b HP (second_bound G (tag (binder_kind lam)) a b)) as IB.
  pose proof (and_right _ _ _ CN) as NB.
  pose proof (lift G P n E HM (normal_length G true P (Succ n) b NB) HI) as HL.
  pose proof (replace_head G lam P r n E _ HM HR HN HI) as BH.
  pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
  pose proof (renaming _ _ S HR) as PR;cbn [rename_formula] in PR.
  pose proof (renaming _ _ S RA) as PA;rewrite result_rename in PA.
  pose proof (renaming _ _ S IB) as PB;rewrite at_rename in PB.
  pose proof (renaming _ _ S NB) as PN;rewrite normal_rename in PN;cbn [rename_term] in PN.
  pose proof (renaming _ _ S BH) as PH;cbn [rename_formula] in PH;unfold ArithmeticHereditaryProgram.query in PH;
    rewrite ArithmeticCallSyntax.invoke_rename in PH;cbn [map] in PH;rewrite !binary_rename in PH.
  eapply ex_elim;[exact HL|].
  unfold shift_formula;rewrite result_rename,binary_rename.
  eapply (binder_constructor _ lam (rename_parameters S P));[relax PM|relax PA| | |relax PH].
  - eapply source_fact;[relax PM|eapply and_left;eapply and_right;apply here].
  - eapply use_at;[relax PM|relax PB|relax PR|relax PN|eapply and_right;eapply and_right;apply here].
Defined.
Definition application_value G P r n E f u (HM:derives G (conditions P)) (HR:derives G (Le r (syntax_bound P)))
  (HP:derives G (before (property P) (binary TApp f u)))
  (HN:derives G (normal false P n (binary TApp f u))) (HI:derives G (identity P n E)) :
  derives G (result P r n E (binary TApp f u)).
Proof.
  pose proof (ArithmeticNormalViews.node_children G AppNode _ _ _ _ _ n f u (normal_model G P HM) HN) as CN.
  eapply ArithmeticHereditaryConstructors.replace_application;[exact (worker_model G P HM)| | | |exact (replace_head G false P r n E _ HM HR HN HI)].
  - eapply (use_at _ false);[exact HM|exact (prior_value G false P _ f HP (first_bound G TApp f u))|exact HR|eapply and_left;exact CN|exact HI].
  - eapply (use_at _ true);[exact HM|exact (prior_value G true P _ u HP (second_bound G TApp f u))|exact HR|eapply and_right;exact CN|exact HI].
  - eapply ArithmeticAtomicApplyConstruction.apply_atomic;[exact HM|eapply and_left;exact CN|exact HR| |].
    + eapply transitive;[exact (normal_length G false P n _ HN)|exact (normal_source_bound G P HM)].
    + eapply transitive;[exact (normal_code G false P n _ HN)|exact (normal_source_bound G P HM)].
Defined.
End ArithmeticIdentityReplaceNodes.
Print Assumptions ArithmeticIdentityReplaceNodes.binder_value.
Print Assumptions ArithmeticIdentityReplaceNodes.application_value.
