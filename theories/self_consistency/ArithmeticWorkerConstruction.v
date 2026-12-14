(** Joint least-relation induction constructs all three destination workers
    and their output Shift, from original source computation and bounded inputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticMembershipInterpretation ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation ArithmeticFiniteRelationInduction ArithmeticFiniteTableInduction ArithmeticRememberedInvariant ArithmeticRememberedClosure ArithmeticHornClosureLaws ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionInvariant ArithmeticWorkerConstructionBranches.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticWorkerConstructionUse ArithmeticWorkerConstructionSource.
From PTSrk.SelfConsistency Require Import ArithmeticOrderDeductions ArithmeticWorkerConstructionOperations ArithmeticWorkerConstructionBounds.
Module ArithmeticWorkerConstruction.
Import ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticWorkerConstructionSource.ArithmeticWorkerConstructionSource.
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticMembershipInterpretation.ArithmeticMembershipInterpretation ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation ArithmeticFiniteRelationInduction.ArithmeticFiniteRelationInduction ArithmeticFiniteTableInduction.ArithmeticFiniteTableInduction ArithmeticRememberedInvariant.ArithmeticRememberedInvariant ArithmeticRememberedClosure.ArithmeticRememberedClosure ArithmeticHornClosureLaws.ArithmeticHornClosureLaws ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax.ArithmeticRelativeInstanceSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionInvariant.ArithmeticWorkerConstructionInvariant ArithmeticWorkerConstructionBranches.ArithmeticWorkerConstructionBranches.
Definition worker_relation P:=ArithmeticRelativeHornSyntax.operator program
  (shift_term (worker_bound P)) (shift_term (syntax_table P)) (shift_term (Succ (syntax_bound P))).
Lemma worker_relation_rename P f : ArithmeticPositiveSyntax.rename (lift_rename f) (worker_relation P)=worker_relation (rename_parameters f P).
Proof. unfold worker_relation;rewrite ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Definition candidate_closed G P Q (HM:derives G (conditions P)) (HR:derives G (candidate P Q)) :
  derives G (ArithmeticPositiveClosureSyntax.closed (worker_relation P) Q (Succ (worker_bound P))).
Proof.
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
  pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite candidate_rename in PR.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply (ArithmeticRememberedClosure.install _ (worker_relation (rename_parameters Datatypes.S P))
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
    + eapply (ArithmeticWorkerConstructionBranches.all_branches _ (rename_parameters Datatypes.S P));[relax PM|relax PR|apply under,here|].
      eapply (ArithmeticRememberedClosure.original_head _ (worker_relation (rename_parameters Datatypes.S P))
        (worker_table (rename_parameters Datatypes.S P)) (property (rename_parameters Datatypes.S P))
        (shift_term Q) (Succ (worker_bound (rename_parameters Datatypes.S P))) (Var 0)).
      * apply least_closed;eapply worker_model;relax PM.
      * relax PR.
      * apply under,here.
      * rewrite <-instance_formula.
        match goal with |-derives ?C _=>change (derives C (program_at program (shift_term (worker_bound P)) (shift_term (syntax_table P))
          (Succ (shift_term (syntax_bound P))) (shift_term Q) (Succ (shift_term (worker_bound P))) (Var 0))) end.
        rewrite program_self;apply here.
    + rewrite program_self;apply here.
Defined.
Definition table_preservation G P (HM:derives G (conditions P)) :
  derives G (ArithmeticFiniteTableInduction.table_closed (worker_relation P) (remember (worker_table P) (property P)) (Succ (worker_bound P))).
Proof.
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
  apply all_intro,imp_intro,imp_intro.
  unfold ArithmeticPositiveActions.insert;rewrite worker_relation_rename.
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
Definition replace G mode P r n E t v k F s (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;v]))
 (NE:derives G (source_environment P n E)) (HK:derives G (Le k n))
 (HR:derives G (rooted P n F)) (HE:derives G (relation mode P k E F))
 (BS:derives G (Le s (range_bound P))) (HI:derives G (input mode P k t s)) :
 derives G (replace_witness P r (Succ n) k F s v).
Proof.
 pose proof (property_of G P Replace [r;n;E;t;v] HM HF) as H;rewrite property_inst in H.
 eapply ArithmeticWorkerConstructionUse.replacement.
 - exact (replace_extract G P (worker_table P) r n E t v (and_left _ _ _ H) HF).
 - exact NE.
 - eapply transitive;[exact HK|exact (ArithmeticWorkerConstructionBounds.source_field G P Replace _ 1 HM HF)].
 - exact (ArithmeticWorkerConstructionOperations.state_bound G P n F HM HR).
 - exact BS.
 - exact HK.
 - exact HR.
 - exact HE.
 - exact HI.
Defined.
Definition apply_worker G P r n f u v k g z (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;n;f;u;v]))
 (NF:derives G (normal P n f)) (NU:derives G (normal P n u))
 (HK:derives G (Le k n)) (BG:derives G (Le g (range_bound P))) (BZ:derives G (Le z (range_bound P)))
 (SF:derives G (shifted P k f g)) (SU:derives G (shifted P k u z)) :
 derives G (application_witness P r (Succ n) g z k v).
Proof.
 pose proof (property_of G P Apply [r;n;f;u;v] HM HF) as H;rewrite property_inst in H.
 eapply ArithmeticWorkerConstructionUse.application.
 - exact (apply_extract G P (worker_table P) r n f u v (and_left _ _ _ (and_right _ _ _ H)) HF).
 - exact NF.
 - exact NU.
 - eapply transitive;[exact HK|exact (ArithmeticWorkerConstructionBounds.source_field G P Apply _ 1 HM HF)].
 - exact BG.
 - exact BZ.
 - exact HK.
 - exact SF.
 - exact SU.
Defined.
Definition substitute G P r m n t u v k s z (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm) [r;m;n;t;u;v]))
 (NU:derives G (normal P n u)) (HZ:derives G (Eq m Zero))
 (HK:derives G (Le k n)) (BS:derives G (Le s (range_bound P))) (BZ:derives G (Le z (range_bound P)))
 (SI:derives G (shifted P (Succ k) t s)) (SU:derives G (shifted P k u z)) :
 derives G (substitution_witness P r Zero (Succ n) s z k v).
Proof.
 pose proof (property_of G P SubstituteForm [r;m;n;t;u;v] HM HF) as H;rewrite property_inst in H.
 eapply ArithmeticWorkerConstructionUse.substitution.
 - exact (substitute_extract G P (worker_table P) r m n t u v (and_right _ _ _ (and_right _ _ _ H)) HF).
 - exact NU.
 - eapply transitive;[exact HK|exact (ArithmeticWorkerConstructionBounds.source_field G P SubstituteForm _ 2 HM HF)].
 - exact BS.
 - exact BZ.
 - exact HZ.
 - exact HK.
 - exact SI.
 - exact SU.
Defined.
End ArithmeticWorkerConstruction.
Print Assumptions ArithmeticWorkerConstruction.candidate_closed.
Print Assumptions ArithmeticWorkerConstruction.all_properties.
Print Assumptions ArithmeticWorkerConstruction.replace.
Print Assumptions ArithmeticWorkerConstruction.apply_worker.
Print Assumptions ArithmeticWorkerConstruction.substitute.
