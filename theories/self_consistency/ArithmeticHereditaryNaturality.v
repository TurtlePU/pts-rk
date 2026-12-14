(** Joint least-relation induction constructs output Shift for all three
    hereditary workers, including both replacement modes and beta substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticMembershipInterpretation ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation ArithmeticFiniteRelationInduction ArithmeticFiniteTableInduction ArithmeticRememberedInvariant ArithmeticRememberedClosure ArithmeticHornClosureLaws ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax ArithmeticHereditaryNaturalityInvariant ArithmeticHereditaryNaturalityBranches.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticHereditaryNaturalityUse ArithmeticHereditaryNaturalityOperations.
Module ArithmeticHereditaryNaturality.
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticMembershipInterpretation.ArithmeticMembershipInterpretation ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation ArithmeticFiniteRelationInduction.ArithmeticFiniteRelationInduction ArithmeticFiniteTableInduction.ArithmeticFiniteTableInduction ArithmeticRememberedInvariant.ArithmeticRememberedInvariant ArithmeticRememberedClosure.ArithmeticRememberedClosure ArithmeticHornClosureLaws.ArithmeticHornClosureLaws ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax.ArithmeticRelativeInstanceSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.ArithmeticHereditaryNaturalitySyntax ArithmeticHereditaryNaturalityInvariant.ArithmeticHereditaryNaturalityInvariant ArithmeticHereditaryNaturalityBranches.ArithmeticHereditaryNaturalityBranches.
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
    + eapply (ArithmeticHereditaryNaturalityBranches.all_branches _ (rename_parameters Datatypes.S P));[relax PM|relax PR|apply under,here].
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
Definition mapped_replace G P r n E t v k F w (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HE:derives G (mapped P k E F))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;v]))
 (HT:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;Succ n;F;t;w])) : derives G (shifted P k v w).
Proof.
 pose proof (property_of G P Replace [r;n;E;t;v] HM HF) as H;rewrite property_inst in H.
 eapply ArithmeticHereditaryNaturalityUse.mapped_use.
 - exact (replace_extract G P (worker_table P) r n E t v (and_left _ _ _ H) HF).
 - exact (ArithmeticHereditaryNaturalityOperations.worker_field G P Replace [r;n;E;t;v] 4 HF).
 - exact HK.
 - exact HE.
 - exact HT.
Defined.
Definition aligned_replace G P r n E t v k F s w (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HE:derives G (aligned P (Succ k) k E F)) (HS:derives G (shifted P (Succ k) t s))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;v]))
 (HT:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;Succ n;F;s;w])) : derives G (shifted P k v w).
Proof.
 pose proof (property_of G P Replace [r;n;E;t;v] HM HF) as H;rewrite property_inst in H.
 eapply ArithmeticHereditaryNaturalityUse.aligned_use.
 - exact (replace_extract G P (worker_table P) r n E t v (and_left _ _ _ H) HF).
 - exact (ArithmeticHereditaryNaturalityOperations.worker_field G P Replace [r;n;E;t;v] 4 HF).
 - exact HK.
 - exact HE.
 - exact HS.
 - exact HT.
Defined.
Definition apply_shift G P r n f u v k g z w (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HS:derives G (shifted P k f g)) (HU:derives G (shifted P k u z))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;n;f;u;v]))
 (HT:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;Succ n;g;z;w])) : derives G (shifted P k v w).
Proof.
 pose proof (property_of G P Apply [r;n;f;u;v] HM HF) as H;rewrite property_inst in H.
 eapply ArithmeticHereditaryNaturalityUse.apply_use.
 - exact (apply_extract G P (worker_table P) r n f u v (and_left _ _ _ (and_right _ _ _ H)) HF).
 - exact (ArithmeticHereditaryNaturalityOperations.worker_field G P Apply [r;n;f;u;v] 4 HF).
 - exact HK.
 - exact HS.
 - exact HU.
 - exact HT.
Defined.
Definition substitute_shift G P r n t u v k s z w (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HS:derives G (shifted P (Succ k) t s)) (HU:derives G (shifted P k u z))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm) [r;Zero;n;t;u;v]))
 (HT:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm) [r;Zero;Succ n;s;z;w])) : derives G (shifted P k v w).
Proof.
 pose proof (property_of G P SubstituteForm [r;Zero;n;t;u;v] HM HF) as H;rewrite property_inst in H.
 eapply ArithmeticHereditaryNaturalityUse.substitute_use.
 - exact (substitute_extract G P (worker_table P) r Zero n t u v (and_right _ _ _ (and_right _ _ _ H)) HF).
 - exact (ArithmeticHereditaryNaturalityOperations.worker_field G P SubstituteForm [r;Zero;n;t;u;v] 5 HF).
 - exact HK.
 - apply eq_reflexivity.
 - exact HS.
 - exact HU.
 - exact HT.
Defined.
Definition universal : derives [] (All (All (All (All (All (All (All (All (All (All ((let P:=HereditaryNaturalityParameters (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) in Imp (conditions P) (ArithmeticFiniteRelationInduction.invariant (remember (worker_table P) (property P)) (worker_table P) (Succ (worker_bound P))))))))))))))).
Proof. apply all_intro;apply all_intro;apply all_intro;apply all_intro;apply all_intro;apply all_intro;apply all_intro;apply all_intro;apply all_intro;apply all_intro;cbn zeta;apply imp_intro;apply all_properties,here. Defined.
End ArithmeticHereditaryNaturality.
Print Assumptions ArithmeticHereditaryNaturality.candidate_closed.
Print Assumptions ArithmeticHereditaryNaturality.all_properties.
Print Assumptions ArithmeticHereditaryNaturality.mapped_replace.
Print Assumptions ArithmeticHereditaryNaturality.aligned_replace.
Print Assumptions ArithmeticHereditaryNaturality.apply_shift.
Print Assumptions ArithmeticHereditaryNaturality.substitute_shift.
Print Assumptions ArithmeticHereditaryNaturality.universal.
