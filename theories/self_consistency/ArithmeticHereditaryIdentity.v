(** Joint least-relation induction proves identity replacement and atomic application. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticMembershipInterpretation ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation ArithmeticFiniteRelationInduction ArithmeticFiniteTableInduction ArithmeticRememberedInvariant ArithmeticRememberedClosure ArithmeticHornClosureLaws ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryIdentitySetup ArithmeticHereditaryIdentitySyntax ArithmeticHereditaryIdentityInvariant ArithmeticHereditaryIdentityBranches.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticVariableIdentity ArithmeticDomainDeductions.
Module ArithmeticHereditaryIdentity.
Import StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticMembershipInterpretation.ArithmeticMembershipInterpretation ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation ArithmeticFiniteRelationInduction.ArithmeticFiniteRelationInduction ArithmeticFiniteTableInduction.ArithmeticFiniteTableInduction ArithmeticRememberedInvariant.ArithmeticRememberedInvariant ArithmeticRememberedClosure.ArithmeticRememberedClosure ArithmeticHornClosureLaws.ArithmeticHornClosureLaws ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax.ArithmeticRelativeInstanceSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryIdentitySetup.ArithmeticHereditaryIdentitySetup ArithmeticHereditaryIdentitySyntax.ArithmeticHereditaryIdentitySyntax ArithmeticHereditaryIdentityInvariant.ArithmeticHereditaryIdentityInvariant ArithmeticHereditaryIdentityBranches.ArithmeticHereditaryIdentityBranches.
Definition relation P:=ArithmeticRelativeHornSyntax.operator program
  (shift_term (worker_bound P)) (shift_term (syntax_table P)) (shift_term (Succ (syntax_bound P))).
Lemma relation_rename P f : ArithmeticPositiveSyntax.rename (lift_rename f) (relation P)=relation (rename_parameters f P).
Proof. unfold relation;rewrite ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Definition candidate_closed G P Q (HM:derives G (conditions P)) (HR:derives G (candidate P Q)) :
  derives G (ArithmeticPositiveClosureSyntax.closed (relation P) Q (Succ (worker_bound P))).
Proof.
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
  pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite candidate_rename in PR.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply (ArithmeticRememberedClosure.install _ (relation (rename_parameters Datatypes.S P))
    (worker_table (rename_parameters Datatypes.S P)) (property (rename_parameters Datatypes.S P))
    (shift_term Q) (Succ (worker_bound (rename_parameters Datatypes.S P))) (Var 0)).
  - apply least_closed;eapply worker_model;relax PM.
  - relax PR.
  - apply under,here.
  - rewrite <-instance_formula.
    match goal with |-derives ?C _=>change (derives C (program_at program (shift_term (worker_bound P)) (shift_term (syntax_table P))
      (Succ (shift_term (syntax_bound P))) (shift_term Q) (Succ (shift_term (worker_bound P))) (Var 0))) end.
    rewrite program_self;apply here.
  - eapply ArithmeticRelativeHornCases.run.
    + eapply (ArithmeticHereditaryIdentityBranches.all_branches _ (rename_parameters Datatypes.S P));[relax PM|relax PR|apply under,here].
    + rewrite program_self;apply here.
Defined.
Definition table_preservation G P (HM:derives G (conditions P)) :
  derives G (ArithmeticFiniteTableInduction.table_closed (relation P) (remember (worker_table P) (property P)) (Succ (worker_bound P))).
Proof.
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
  apply all_intro,imp_intro,imp_intro.
  unfold ArithmeticPositiveActions.insert;rewrite relation_rename.
  eapply (candidate_closed _ (rename_parameters Datatypes.S P));[relax PM|].
  unfold candidate.
  match goal with |-derives ?C _=>change (derives C (ArithmeticFiniteSets.ArithmeticFiniteSets.realizes
    (remember (shift_term (worker_table P)) (property (rename_parameters Datatypes.S P))) (Var 0) (Succ (shift_term (worker_bound P))))) end.
  rewrite <-(property_rename P Datatypes.S).
  unfold shift_term;rewrite <-(remember_rename (worker_table P) (property P) Datatypes.S).
  apply here.
Defined.
Definition all_properties G P (HM:derives G (conditions P)) :
  derives G (ArithmeticFiniteRelationInduction.invariant (remember (worker_table P) (property P)) (worker_table P) (Succ (worker_bound P))).
Proof.
  eapply ArithmeticFiniteTableInduction.induction;[apply remember_bounded,property_bounded|exact (worker_model G P HM)|exact (table_preservation G P HM)].
Defined.
Definition property_of G P op xs (HM:derives G (conditions P))
  (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot op) xs)) :
  derives G (inst (query op xs) (property P)).
Proof.
  pose proof (use_row G _ (Succ (worker_bound P)) (query op xs) (all_properties G P HM) (and_left _ _ _ HF)) as H.
  change (derives G (Imp (inst (query op xs) (membership (worker_table P)))
    (inst (query op xs) (remember (worker_table P) (property P))))) in H.
  rewrite membership_inst,remember_inst in H.
  exact (and_right _ _ _ (imp_elim _ _ _ H (and_right _ _ _ HF))).
Defined.
Definition replace_identity G P r n E t v (HM:derives G (conditions P))
  (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;v]))
  (HN:derives G (normal P n t)) (HE:derives G (variables P E)) : derives G (Eq v t).
Proof.
  pose proof (property_of G P Replace [r;n;E;t;v] HM HF) as H;rewrite property_inst in H.
  exact (replace_use G P r n E t v (replace_extract G P (worker_table P) r n E t v (and_left _ _ _ H) HF) HN HE).
Defined.
Definition apply_atomic G P r n f u v (HM:derives G (conditions P))
  (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;n;f;u;v]))
  (HA:derives G (atomic P n f)) : derives G (Eq v (binary TApp f u)).
Proof.
  pose proof (property_of G P Apply [r;n;f;u;v] HM HF) as H;rewrite property_inst in H.
  exact (apply_use G P r n f u v (apply_extract G P (worker_table P) r n f u v (and_right _ _ _ H) HF) HA).
Defined.
Definition identity_replace G P r n E t v (HM:derives G (conditions P))
  (HI:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Identity) [n;E]))
  (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;v]))
  (HN:derives G (normal P n t)) : derives G (Eq v t).
Proof.
  eapply replace_identity;[exact HM|exact HF|exact HN|].
  eapply ArithmeticVariableIdentity.from_bounds;[exact (original_model G P HM)|exact (entry_model G P HM)|exact (worker_model G P HM)|exact (capacities G P HM)|exact (zero_capacity G P HM)|exact HI].
Defined.
End ArithmeticHereditaryIdentity.
Print Assumptions ArithmeticHereditaryIdentity.all_properties.
Print Assumptions ArithmeticHereditaryIdentity.replace_identity.
Print Assumptions ArithmeticHereditaryIdentity.apply_atomic.
Print Assumptions ArithmeticHereditaryIdentity.identity_replace.
