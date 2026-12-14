(** Fixed initial resources use the proved work ceiling of the small source
    model. Actual original, normalized and worker facts are transported. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticExponentLaws
 ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticHereditaryFacts
 ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticHereditaryCarrier
 ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticWorkerWorkBounds
 ArithmeticReadbackMassResources ArithmeticWorkerWorkSyntax ArithmeticWorkerWorkCoverage ArithmeticWorkerWorkTransport
 ArithmeticJointReadbackSetup ArithmeticJointReadbackData ArithmeticJointReadbackResources
 ArithmeticJointReadbackCapacities ArithmeticJointReadbackInitialResources
 ArithmeticJointReadbackModelSyntax ArithmeticJointReadbackModels.
Module ArithmeticJointReadbackInitialSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup
 ArithmeticJointReadbackData.ArithmeticJointReadbackData
 ArithmeticJointReadbackResources.ArithmeticJointReadbackResources
 ArithmeticJointReadbackInitialResources.ArithmeticJointReadbackInitialResources.
Definition parameters B V M Q H R T S J Z U N L:=initial_instance B V M
 (ArithmeticWorkerWorkBounds.limit M) Q (ArithmeticWorkerWorkBounds.maximum M) H R T S J Z U N L.
Definition models B V M Q R H T S J Z U N L:=ArithmeticJointReadbackModelSyntax.models
 B V M (ArithmeticWorkerWorkBounds.limit M)
 (mass_budget Q (ArithmeticWorkerWorkBounds.maximum M))
 (context_budget M Q (ArithmeticWorkerWorkBounds.maximum M))
 (count_budget M Q (ArithmeticWorkerWorkBounds.maximum M))
 (code_budget M Q (ArithmeticWorkerWorkBounds.maximum M)) R H T S J Z U N L.
Definition package B V M Q:=ArithmeticJointReadbackModelSyntax.package
 B V M (ArithmeticWorkerWorkBounds.limit M)
 (mass_budget Q (ArithmeticWorkerWorkBounds.maximum M))
 (context_budget M Q (ArithmeticWorkerWorkBounds.maximum M))
 (count_budget M Q (ArithmeticWorkerWorkBounds.maximum M))
 (code_budget M Q (ArithmeticWorkerWorkBounds.maximum M)).
Lemma parameters_rename B V M Q H R T S J Z U N L rho : rename_parameters rho (parameters B V M Q H R T S J Z U N L)=parameters (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Q) (rename_term rho H) (rename_term rho R) (rename_term rho T) (rename_term rho S) (rename_term rho J) (rename_term rho Z) (rename_term rho U) (rename_term rho N) (rename_term rho L).
Proof. unfold parameters;rewrite initial_instance_rename,!ArithmeticWorkerWorkBounds.limit_rename,!ArithmeticWorkerWorkBounds.maximum_rename;reflexivity. Qed.
Lemma parameters_subst B V M Q H R T S J Z U N L rho : subst_parameters rho (parameters B V M Q H R T S J Z U N L)=parameters (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Q) (subst_term rho H) (subst_term rho R) (subst_term rho T) (subst_term rho S) (subst_term rho J) (subst_term rho Z) (subst_term rho U) (subst_term rho N) (subst_term rho L).
Proof. unfold parameters;rewrite initial_instance_subst,!ArithmeticWorkerWorkBounds.limit_subst,!ArithmeticWorkerWorkBounds.maximum_subst;reflexivity. Qed.
Lemma models_rename B V M Q R H T S J Z U N L rho : rename_formula rho (models B V M Q R H T S J Z U N L)=models (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Q) (rename_term rho R) (rename_term rho H) (rename_term rho T) (rename_term rho S) (rename_term rho J) (rename_term rho Z) (rename_term rho U) (rename_term rho N) (rename_term rho L).
Proof. unfold models;rewrite ArithmeticJointReadbackModelSyntax.models_rename,!mass_budget_rename,!context_budget_rename,!count_budget_rename,!code_budget_rename,!ArithmeticWorkerWorkBounds.limit_rename,!ArithmeticWorkerWorkBounds.maximum_rename;reflexivity. Qed.
Lemma models_subst B V M Q R H T S J Z U N L rho : subst_formula rho (models B V M Q R H T S J Z U N L)=models (subst_term rho B) (subst_term rho V) (subst_term rho M) (subst_term rho Q) (subst_term rho R) (subst_term rho H) (subst_term rho T) (subst_term rho S) (subst_term rho J) (subst_term rho Z) (subst_term rho U) (subst_term rho N) (subst_term rho L).
Proof. unfold models;rewrite ArithmeticJointReadbackModelSyntax.models_subst,!mass_budget_subst,!context_budget_subst,!count_budget_subst,!code_budget_subst,!ArithmeticWorkerWorkBounds.limit_subst,!ArithmeticWorkerWorkBounds.maximum_subst;reflexivity. Qed.
Lemma package_rename B V M Q rho : rename_formula rho (package B V M Q)=package (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Q).
Proof. unfold package;rewrite ArithmeticJointReadbackModelSyntax.package_rename,!mass_budget_rename,!context_budget_rename,!count_budget_rename,!code_budget_rename,!ArithmeticWorkerWorkBounds.limit_rename,!ArithmeticWorkerWorkBounds.maximum_rename;reflexivity. Qed.
Lemma normal_bound_rename B V M Q H R T S J Z U N L rho : rename_term rho (normal_bound (parameters B V M Q H R T S J Z U N L))=normal_bound (parameters (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Q) (rename_term rho H) (rename_term rho R) (rename_term rho T) (rename_term rho S) (rename_term rho J) (rename_term rho Z) (rename_term rho U) (rename_term rho N) (rename_term rho L)).
Proof. exact (f_equal normal_bound (parameters_rename B V M Q H R T S J Z U N L rho)). Qed.
Definition ready G B V M Q R H T S J Z U N L
 (HM:derives G (models B V M Q R H T S J Z U N L)) :
 derives G (conditions (parameters B V M Q H R T S J Z U N L)).
Proof. exact (ArithmeticJointReadbackModelSyntax.ready G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HM). Defined.
Definition construct G B V M Q : derives G (package B V M Q).
Proof. apply ArithmeticJointReadbackModels.construct. Defined.
Definition initial G B V M Q H R T S J Z U N L w c n k
 (HW:derives G (Le w (ArithmeticWorkerWorkBounds.maximum M)))
 (HC:derives G (Le c Q)) (HN:derives G (Le n Q)) (HK:derives G (Le k Q)) :
 derives G (common (parameters B V M Q H R T S J Z U N L)
 (ArithmeticReadbackMassResources.logarithm Q) w (Succ c) (seed_count M Q)
 (seed_code M Q (ArithmeticWorkerWorkBounds.maximum M)) n k).
Proof. apply ArithmeticJointReadbackInitialResources.ready;
 [exact HW|apply successor_monotone;exact HC|exact HN|exact HK]. Defined.
Definition seed_bound G M Q t (HT:derives G (Le t Q)) : derives G (Le t (Exp (seed_count M Q))).
Proof.
 eapply transitive;[exact HT|].
 eapply transitive;[|apply ArithmeticExponentLaws.lower].
 do 2 apply successor_right;apply ArithmeticDigitBounds.extend_left.
Defined.
Definition original_cover G B V M Q H R T S J Z U N L :
 derives G (Le B (syntax_bound (parameters B V M Q H R T S J Z U N L))).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition normal_cover G B V M Q H R T S J Z U N L :
 derives G (Le V (normal_bound (parameters B V M Q H R T S J Z U N L))).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition original_fact G B V M Q H R T S J Z U N L R0 op xs
 (HM:derives G (conditions (parameters B V M Q H R T S J Z U N L)))
 (MR:derives G (ArithmeticCheckerFacts.model B R0 (Succ B)))
 (HF:derives G (ArithmeticCheckerFacts.fact R0 (Succ B) op xs)) :
 derives G (ArithmeticCheckerFacts.fact R (Succ (syntax_bound (parameters B V M Q H R T S J Z U N L))) op xs).
Proof. eapply ArithmeticModelCarrier.original_fact;
 [apply original_cover|exact MR|exact (original_model G _ HM)|exact HF]. Defined.
Definition normalized_fact G B V M Q H R T S J Z U N L R0 T0 op xs
 (HM:derives G (conditions (parameters B V M Q H R T S J Z U N L)))
 (MR:derives G (ArithmeticCheckerFacts.model B R0 (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model V R0 (Succ B) T0 (Succ V)))
 (HF:derives G (ArithmeticNormalizedFacts.fact T0 (Succ V) op xs)) :
 derives G (ArithmeticNormalizedFacts.fact T (Succ (normal_bound (parameters B V M Q H R T S J Z U N L))) op xs).
Proof. eapply ArithmeticRelativeModelCarrier.two_model_fact;
 [apply normal_cover|apply original_cover|exact MR|exact (original_model G _ HM)|exact MT|exact (normal_model G _ HM)|exact HF]. Defined.
Definition source_fact G B V M Q H R T S J Z U N L R0 S0 op xs
 (HM:derives G (conditions (parameters B V M Q H R T S J Z U N L)))
 (MR:derives G (ArithmeticCheckerFacts.model B R0 (Succ B)))
 (MS:derives G (ArithmeticHereditaryFacts.model M R0 (Succ B) S0 (Succ M)))
 (HF:derives G (ArithmeticHereditaryFacts.fact S0 (Succ M) op xs)) :
 derives G (ArithmeticHereditaryFacts.fact S (Succ M) op xs).
Proof. eapply ArithmeticHereditaryCarrier.two_model_fact;
 [apply reflexive|apply original_cover|exact MR|exact (original_model G _ HM)|exact MS|exact (source_model G _ HM)|exact HF]. Defined.
Definition worker G B V M Q H R T S J Z U N L op xs
 (HL:length xs=ArithmeticWorkerWorkBounds.arity op)
 (HM:derives G (conditions (parameters B V M Q H R T S J Z U N L)))
 (HF:derives G (source (parameters B V M Q H R T S J Z U N L) op xs)) :
 derives G (ArithmeticWorkerWorkSyntax.result M (ArithmeticWorkerWorkBounds.limit M) J op xs).
Proof. eapply ArithmeticWorkerWorkCoverage.coverage;
 [exact HL|exact (source_model G _ HM)|exact (work_model G _ HM)|exact HF]. Defined.
End ArithmeticJointReadbackInitialSetup.
Print Assumptions ArithmeticJointReadbackInitialSetup.construct.
Print Assumptions ArithmeticJointReadbackInitialSetup.worker.
