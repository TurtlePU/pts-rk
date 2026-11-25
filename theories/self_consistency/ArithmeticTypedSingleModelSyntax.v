(** Seven earlier tables are independent of the 53-table typed-lift package.
    Their conjunction retains all concrete witnesses without duplicating that package. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticFiniteSetActions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticCheckerFacts
 ArithmeticNormalizedFacts ArithmeticHereditaryFacts ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentBounds
 ArithmeticHereditaryNormalSetup ArithmeticIdentityReplaceSetup ArithmeticIdentityReplacementModels
 ArithmeticHornModelSubstitution ArithmeticWorkerConstructionModelActions ArithmeticTypedLiftModelLimits
 ArithmeticTypedLiftModelSyntax ArithmeticTypedLiftSetup ArithmeticTypedSingleSetup ArithmeticTypedSingleModelLimits.
Module ArithmeticTypedSingleModelSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution
 ArithmeticTypedSingleModelLimits.ArithmeticTypedSingleModelLimits.
Definition auxiliary_limit P:=Add (lookup_limit P) (Add (ArithmeticHereditaryNormalSetup.normal_bound P)
 (Add (syntax_limit P) (Add (normal_limit P) (Add (worker_limit P) (entry_limit P))))).
Definition storage P:=capacity (Succ (auxiliary_limit P)).
Lemma auxiliary_limit_rename P f : rename_term f (auxiliary_limit P)=auxiliary_limit (ArithmeticHereditaryNormalSetup.rename_parameters f P).
Proof. unfold auxiliary_limit;cbn [rename_term];rewrite lookup_limit_rename,syntax_limit_rename,normal_limit_rename,worker_limit_rename,entry_limit_rename;reflexivity. Qed.
Lemma storage_rename P f : rename_term f (storage P)=storage (ArithmeticHereditaryNormalSetup.rename_parameters f P).
Proof. unfold storage,capacity;cbn [rename_term];rewrite auxiliary_limit_rename;reflexivity. Qed.
Lemma auxiliary_limit_subst P f : subst_term f (auxiliary_limit P)=auxiliary_limit (ArithmeticHereditaryNormalSetup.subst_parameters f P).
Proof. unfold auxiliary_limit;cbn [subst_term];rewrite lookup_limit_subst,syntax_limit_subst,normal_limit_subst,worker_limit_subst,entry_limit_subst;reflexivity. Qed.
Lemma storage_subst P f : subst_term f (storage P)=storage (ArithmeticHereditaryNormalSetup.subst_parameters f P).
Proof. unfold storage,capacity;cbn [subst_term];rewrite auxiliary_limit_subst;reflexivity. Qed.
Definition point P R N IR IN IT IU IA:=And (ArithmeticCheckerFacts.model (lookup_limit P) R (Succ (lookup_limit P))) (And (ArithmeticNormalizedFacts.model (ArithmeticHereditaryNormalSetup.normal_bound P) R (Succ (lookup_limit P)) N (Succ (ArithmeticHereditaryNormalSetup.normal_bound P))) (And (ArithmeticCheckerFacts.model (syntax_limit P) IR (Succ (syntax_limit P))) (And (ArithmeticNormalizedFacts.model (normal_limit P) IR (Succ (syntax_limit P)) IN (Succ (normal_limit P))) (And (ArithmeticHereditaryFacts.model (syntax_limit P) IR (Succ (syntax_limit P)) IT (Succ (syntax_limit P))) (And (ArithmeticHereditaryFacts.model (worker_limit P) IR (Succ (syntax_limit P)) IU (Succ (worker_limit P))) (And (ArithmeticVariableEnvironmentProgram.model (entry_limit P) IR (Succ (syntax_limit P)) IA (Succ (entry_limit P))) (Eq Zero Zero))))))).
Definition auxiliary P:=exists_block 7 (storage P)
 (point (ArithmeticHereditaryNormalSetup.up_parameters 7 P) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition package P:=And (auxiliary P) (ArithmeticTypedLiftModelSyntax.package P (template P)).
Lemma point_bounded P R N IR IN IT IU IA : bounded (point P R N IR IN IT IU IA).
Proof. unfold point;apply bounded_and;[apply original_model_bounded|].
 apply bounded_and;[apply ArithmeticWorkerConstructionModelActions.normalized_bounded|].
 apply bounded_and;[apply original_model_bounded|].
 apply bounded_and;[apply ArithmeticWorkerConstructionModelActions.normalized_bounded|].
 apply bounded_and;[apply hereditary_model_bounded|].
 apply bounded_and;[apply hereditary_model_bounded|].
 apply bounded_and;[apply ArithmeticVariableEnvironmentProgram.model_bounded|constructor]. Qed.
Lemma auxiliary_bounded P : bounded (auxiliary P).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma package_bounded P : bounded (package P).
Proof. apply bounded_and;[apply auxiliary_bounded|apply ArithmeticTypedLiftModelSyntax.stage_0_bounded]. Qed.
Lemma point_rename P R N IR IN IT IU IA f : rename_formula f (point P R N IR IN IT IU IA)=
 point (ArithmeticHereditaryNormalSetup.rename_parameters f P) (rename_term f R) (rename_term f N)
 (rename_term f IR) (rename_term f IN) (rename_term f IT) (rename_term f IU) (rename_term f IA).
Proof. unfold point;cbn [rename_formula];rewrite !model_rename,!ArithmeticNormalizedFacts.model_rename,!ArithmeticHereditaryFacts.model_rename,ArithmeticVariableEnvironmentProgram.model_rename;cbn [rename_term];
 rewrite !lookup_limit_rename,!syntax_limit_rename,!normal_limit_rename,!worker_limit_rename,!entry_limit_rename;reflexivity. Qed.
Lemma auxiliary_rename P f : rename_formula f (auxiliary P)=auxiliary (ArithmeticHereditaryNormalSetup.rename_parameters f P).
Proof. unfold auxiliary;rewrite block_rename,point_rename,storage_rename,ArithmeticHereditaryNormalSetup.up_parameters_rename;
 cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst P R N IR IN IT IU IA f : subst_formula f (point P R N IR IN IT IU IA)=
 point (ArithmeticHereditaryNormalSetup.subst_parameters f P) (subst_term f R) (subst_term f N)
 (subst_term f IR) (subst_term f IN) (subst_term f IT) (subst_term f IU) (subst_term f IA).
Proof. unfold point;cbn [subst_formula];rewrite !original_model_subst,!ArithmeticWorkerConstructionModelActions.normalized_subst,!hereditary_model_subst,ArithmeticVariableEnvironmentProgram.model_subst;cbn [subst_term];
 rewrite !lookup_limit_subst,!syntax_limit_subst,!normal_limit_subst,!worker_limit_subst,!entry_limit_subst;reflexivity. Qed.
Lemma auxiliary_subst P f : subst_formula f (auxiliary P)=auxiliary (ArithmeticHereditaryNormalSetup.subst_parameters f P).
Proof. unfold auxiliary;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,ArithmeticHereditaryNormalSetup.up_parameters_subst;
 cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma package_rename P f : rename_formula f (package P)=package (ArithmeticHereditaryNormalSetup.rename_parameters f P).
Proof. unfold package;cbn [rename_formula];rewrite auxiliary_rename,ArithmeticTypedLiftModelSyntax.stage_0_rename,template_rename;reflexivity. Qed.
Definition introduce G P R N IR IN IT IU IA
 (BR:derives G (Le R (storage P)))
 (BN:derives G (Le N (storage P)))
 (BIR:derives G (Le IR (storage P)))
 (BIN:derives G (Le IN (storage P)))
 (BIT:derives G (Le IT (storage P)))
 (BIU:derives G (Le IU (storage P)))
 (BIA:derives G (Le IA (storage P)))
 (HM:derives G (point P R N IR IN IT IU IA)) : derives G (auxiliary P).
Proof.
 unfold auxiliary;eapply (ArithmeticWitnessAssignments.witnesses _ 7 _ _
 (fun z=>match z with 0=>IA|1=>IU|2=>IT|3=>IN|4=>IR|5=>N|_=>R end)).
 - intros [|[|[|[|[|[|[|z]]]]]]] Hz;try lia;assumption.
 - rewrite point_subst,ArithmeticHereditaryNormalSetup.parameters_assign;cbn [subst_term];exact HM.
Defined.
Definition identity_models G P R N IR IN IT IU IA
 (HM:derives G (point P R N IR IN IT IU IA)) : derives G
 (ArithmeticIdentityReplaceSetup.conditions (identity_instance P IR IN IT IU IA)).
Proof.
 unfold ArithmeticIdentityReplaceSetup.conditions.
 apply and_intro;[eapply and_left;eapply and_right;eapply and_right;exact HM|].
 apply and_intro;[eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HM|].
 apply and_intro;[eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM|].
 apply and_intro;[eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM|].
 apply and_intro;[eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM|].
 apply and_intro;[apply identity_capacity|apply and_intro;apply reflexive].
Defined.
Definition ready G P R N IR IN IT IU IA a
 (HM:derives G (point P R N IR IN IT IU IA))
 (MH:derives G (ArithmeticTypedLiftSetup.conditions (ArithmeticTypedLiftModelLimits.instance P (template P) a))) : derives G
 (ArithmeticTypedSingleSetup.conditions (instance P R N IR IN IT IU IA a)).
Proof. eapply ArithmeticTypedSingleModelLimits.ready;
 [exact MH|exact (identity_models G P R N IR IN IT IU IA HM)|eapply and_left;exact HM|eapply and_left;eapply and_right;exact HM]. Defined.
End ArithmeticTypedSingleModelSyntax.
Print Assumptions ArithmeticTypedSingleModelSyntax.ready.
Print Assumptions ArithmeticTypedSingleModelSyntax.introduce.
