(** Uniform raw replacement totality with a capacity depending only on an
    explicit bound for n, k, E and t. Input facts may come from arbitrary
    larger or smaller original models. All auxiliary models are constructed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticEnvironmentScopeRecovery ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticOriginalModelExistence ArithmeticIteratedEnvironmentBounds ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax ArithmeticIteratedEnvironmentModels ArithmeticIteratedEnvironmentModelSyntax ArithmeticRawReplacementTotalModelSyntax ArithmeticConstructedRawReplacement ArithmeticHornModelSubstitution ArithmeticIteratedEnvironmentModelActions.
From PTSrk.SelfConsistency Require Import ArithmeticFiniteSetActions.
Module ArithmeticUniformRawReplacement.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallBounds.ArithmeticCallBounds ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.

Definition data_limit A:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [A;A;A].
Definition syntax_limit A:=ArithmeticEnvironmentScopeRecovery.syntax_limit (data_limit A).
Definition basis A R T H O S U M F V I:=ArithmeticIteratedEnvironmentBounds.instance
 (syntax_limit A) (data_limit A) R T H O S U M F V I.
Definition dummy A:=basis A Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero.
Definition size A:=ArithmeticRawReplacementTotalModelSyntax.size (dummy A).
Definition storage A:=ArithmeticRawReplacementTotalModelSyntax.cap (dummy A).
Definition package A n k E t:=ArithmeticConstructedRawReplacement.package (dummy A) n k E t.
Definition inputs B R V U A n k E t:=And (model B R (Succ B))
 (And (ArithmeticHereditaryFacts.model V R (Succ B) U (Succ V))
 (And (ArithmeticEnvironmentScopeRecovery.scoped U V n k E)
 (And (fact R (Succ B) Scope [k;t])
 (And (Le n A) (And (Le k A) (And (Le E A) (Le t A))))))).
Lemma data_limit_rename A f : rename_term f (data_limit A)=data_limit (rename_term f A).
Proof. reflexivity. Qed.
Lemma data_limit_subst A f : subst_term f (data_limit A)=data_limit (subst_term f A).
Proof. reflexivity. Qed.
Lemma syntax_limit_rename A f : rename_term f (syntax_limit A)=syntax_limit (rename_term f A).
Proof. reflexivity. Qed.
Lemma syntax_limit_subst A f : subst_term f (syntax_limit A)=syntax_limit (subst_term f A).
Proof. reflexivity. Qed.
Lemma basis_rename A R T H O S U M F V I f : ArithmeticIteratedEnvironmentSetup.rename_parameters f (basis A R T H O S U M F V I)=basis
 (rename_term f A) (rename_term f R) (rename_term f T) (rename_term f H) (rename_term f O) (rename_term f S) (rename_term f U) (rename_term f M) (rename_term f F) (rename_term f V) (rename_term f I).
Proof. unfold basis;rewrite ArithmeticIteratedEnvironmentBounds.instance_rename,syntax_limit_rename,data_limit_rename;reflexivity. Qed.
Lemma size_rename A f : rename_term f (size A)=size (rename_term f A).
Proof. unfold size,dummy;rewrite ArithmeticRawReplacementTotalModelSyntax.size_rename,basis_rename;reflexivity. Qed.
Lemma size_subst A f : subst_term f (size A)=size (subst_term f A).
Proof. unfold size,dummy,basis;rewrite ArithmeticRawReplacementTotalModelSyntax.size_subst,ArithmeticIteratedEnvironmentBounds.instance_subst,syntax_limit_subst,data_limit_subst;reflexivity. Qed.
Lemma storage_rename A f : rename_term f (storage A)=storage (rename_term f A).
Proof. unfold storage,dummy;rewrite ArithmeticRawReplacementTotalModelSyntax.cap_rename,basis_rename;reflexivity. Qed.
Lemma package_rename A n k E t f : rename_formula f (package A n k E t)=package (rename_term f A) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f t).
Proof. unfold package,dummy;rewrite ArithmeticConstructedRawReplacement.package_rename,basis_rename;reflexivity. Qed.
Lemma inputs_rename B R V U A n k E t f : rename_formula f (inputs B R V U A n k E t)=inputs
 (rename_term f B) (rename_term f R) (rename_term f V) (rename_term f U) (rename_term f A) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f t).
Proof. unfold inputs;cbn [rename_formula];rewrite model_rename,ArithmeticHereditaryFacts.model_rename,ArithmeticEnvironmentScopeRecovery.scoped_rename,fact_rename;reflexivity. Qed.
Definition data_cover G A : derives G (Le A (data_limit A)).
Proof. exact (call_field G (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [A;A;A] 0). Defined.
Definition environment_bound G A n k E (HN:derives G (Le n A)) (HK:derives G (Le k A)) (HE:derives G (Le E A)) :
 derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;k;E]) (data_limit A)).
Proof. apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HN|apply pair_monotone;[exact HK|apply pair_monotone;[exact HE|apply reflexive]]]]. Defined.
Definition with_iterated G A R T H O S U M F V I n k E t
 (HM:derives G (ArithmeticIteratedEnvironmentSetup.conditions (basis A R T H O S U M F V I)))
 (HE:derives G (ArithmeticEnvironmentScopeRecovery.scoped T (data_limit A) n k E))
 (HT:derives G (fact R (Succ (syntax_limit A)) Scope [k;t])) : derives G (package A n k E t).
Proof.
 change (derives G (ArithmeticConstructedRawReplacement.package (basis A R T H O S U M F V I) n k E t)).
 exact (ArithmeticConstructedRawReplacement.construct G (basis A R T H O S U M F V I) n k E t HM HE HT).
Defined.
Definition from_small G A R T n k E t
 (MR:derives G (model (syntax_limit A) R (Succ (syntax_limit A))))
 (MT:derives G (ArithmeticHereditaryFacts.model (data_limit A) R (Succ (syntax_limit A)) T (Succ (data_limit A))))
 (HE:derives G (ArithmeticEnvironmentScopeRecovery.scoped T (data_limit A) n k E))
 (HT:derives G (fact R (Succ (syntax_limit A)) Scope [k;t])) : derives G (package A n k E t).
Proof.
 pose (C:=ArithmeticFiniteSetActions.capacity (Succ (ArithmeticIteratedEnvironmentBounds.target_limit (syntax_limit A) (data_limit A)))).
 pose proof (push 8 C G _ HE) as PE;unfold raise in PE;rewrite ArithmeticEnvironmentScopeRecovery.scoped_rename in PE;cbn [rename_term] in PE;rewrite data_limit_rename in PE.
 pose proof (push 8 C G _ HT) as PT;unfold raise in PT;rewrite fact_rename in PT;cbn [map rename_term] in PT;rewrite syntax_limit_rename in PT.
 pose proof (ArithmeticIteratedEnvironmentModels.construct G (syntax_limit A) (data_limit A) R T MR MT) as H.
 unfold ArithmeticIteratedEnvironmentModelSyntax.package in H.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H].
 unfold raise;rewrite package_rename.
 eapply (with_iterated _ (up 8 A) (up 8 R) (up 8 T) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply here|relax PE|relax PT].
Defined.
Definition with_helpers G B R V U A S Q n k E t
 (HI:derives G (inputs B R V U A n k E t))
 (MS:derives G (model (syntax_limit A) S (Succ (syntax_limit A))))
 (MQ:derives G (ArithmeticHereditaryFacts.model (data_limit A) S (Succ (syntax_limit A)) Q (Succ (data_limit A)))) :
 derives G (package A n k E t).
Proof.
 pose proof (and_left _ _ _ HI) as MR.
 pose proof (and_right _ _ _ HI) as H1;pose proof (and_left _ _ _ H1) as MU.
 pose proof (and_right _ _ _ H1) as H2;pose proof (and_left _ _ _ H2) as HE.
 pose proof (and_right _ _ _ H2) as H3;pose proof (and_left _ _ _ H3) as HT.
 pose proof (and_right _ _ _ H3) as H4;pose proof (and_left _ _ _ H4) as BN.
 pose proof (and_right _ _ _ H4) as H5;pose proof (and_left _ _ _ H5) as BK.
 pose proof (and_right _ _ _ H5) as H6;pose proof (and_left _ _ _ H6) as BE;pose proof (and_right _ _ _ H6) as BT.
 eapply from_small;[exact MS|exact MQ| |].
 - eapply ArithmeticEnvironmentScopeRecovery.recover;[exact MR|exact MU|exact MS|exact MQ|apply reflexive|exact HE|apply environment_bound;assumption].
 - eapply ArithmeticScopeModelRecovery.from_fields;[exact MR|exact MS|apply reflexive|exact HT| |].
   + eapply transitive;[exact BK|apply data_cover].
   + eapply transitive;[exact BT|apply data_cover].
Defined.
Definition after_s G B R V U A S n k E t
 (HI:derives G (inputs B R V U A n k E t))
 (MS:derives G (model (syntax_limit A) S (Succ (syntax_limit A)))) : derives G (package A n k E t).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS;cbn [rename_term] in PS;rewrite syntax_limit_rename in PS.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G (data_limit A) S (Succ (syntax_limit A)) (Succ (data_limit A)))|].
 unfold shift_formula;rewrite package_rename.
 eapply with_helpers;[relax PI|relax PS|eapply and_right;apply here].
Defined.
Definition construct G B R V U A n k E t (HI:derives G (inputs B R V U A n k E t)) : derives G (package A n k E t).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (syntax_limit A) (Succ (syntax_limit A)))|].
 unfold shift_formula;rewrite package_rename.
 eapply after_s;[relax PI|eapply and_right;apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 9
 (Imp (inputs (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))
 (package (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 9 apply all_intro;apply imp_intro;eapply construct;apply here. Defined.
End ArithmeticUniformRawReplacement.
Print Assumptions ArithmeticUniformRawReplacement.construct.
Print Assumptions ArithmeticUniformRawReplacement.universal.
