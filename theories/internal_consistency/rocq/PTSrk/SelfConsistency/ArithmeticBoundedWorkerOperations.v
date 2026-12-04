(** Proved carrier inclusions and constructed roots used by the joint
    worker induction. All exported facts belong to the original programs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNaturalitySetup ArithmeticEnvironmentMapSetup ArithmeticIteratedEnvironmentSetup ArithmeticOffsetEnvironmentSetup ArithmeticPolynomialWorkerOutput ArithmeticPolynomialWorkerScope ArithmeticWorkerRootState ArithmeticWorkerRootStep ArithmeticSourceDepthExport ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticEnvironmentLiftBudget ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticBoundedWorkerSyntax ArithmeticBoundedWorkerSetup.
Module ArithmeticBoundedWorkerOperations.
Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticBoundedWorkerSyntax.ArithmeticBoundedWorkerSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticBoundedWorkerSetup.ArithmeticBoundedWorkerSetup.
Definition source_worker_cover G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticHereditaryNormalSetup.worker_bound (source P)) (ArithmeticHereditaryNaturalitySetup.worker_bound (transport P))).
Proof. apply forget_successor,forget_successor;exact (source_ambient_cover G P HM). Defined.
Definition completion_include G P (HM:derives G (conditions P)) : derives G (Le (ArithmeticHereditaryNaturalitySetup.syntax_bound (transport P)) (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P))).
Proof. exact (ArithmeticEnvironmentMapSetup.syntax_capacity G (ArithmeticHereditaryNaturalitySetup.base (transport P)) (ArithmeticHereditaryNaturalitySetup.map_conditions G (transport P) (transport_conditions G P HM))). Defined.
Definition source_field G P op xs j (HF:derives G (fact (ArithmeticHereditaryNormalSetup.worker_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.worker_bound (source P))) (slot op) xs)) : derives G (Le (nth j xs Zero) (ArithmeticHereditaryNormalSetup.worker_bound (source P))).
Proof. apply reflects;exact (field_bound G _ _ _ xs j HF). Defined.
Definition export_syntax G P op xs (HM:derives G (conditions P)) (HF:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) op xs)) : derives G (fact (ArithmeticHereditaryNaturalitySetup.syntax_table (transport P)) (Succ (ArithmeticHereditaryNaturalitySetup.syntax_bound (transport P))) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (source_syntax_include G P HM) (ArithmeticHereditaryNormalSetup.original_model G (source P) (source_conditions G P HM)) (ArithmeticHereditaryNaturalitySetup.original_model G (transport P) (transport_conditions G P HM)) HF). Defined.
Definition export_source G P op xs (HM:derives G (conditions P)) (HF:derives G (fact (ArithmeticHereditaryNormalSetup.worker_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.worker_bound (source P))) (slot op) xs)) : derives G (fact (ArithmeticHereditaryNaturalitySetup.worker_table (transport P)) (Succ (ArithmeticHereditaryNaturalitySetup.worker_bound (transport P))) (slot op) xs).
Proof. exact (ArithmeticHereditaryCarrier.two_model_fact G (ArithmeticHereditaryNormalSetup.worker_bound (source P)) (ArithmeticHereditaryNaturalitySetup.worker_bound (transport P)) (ArithmeticHereditaryNormalSetup.syntax_bound (source P)) (ArithmeticHereditaryNaturalitySetup.syntax_bound (transport P)) (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (ArithmeticHereditaryNaturalitySetup.syntax_table (transport P)) (ArithmeticHereditaryNormalSetup.worker_table (source P)) (ArithmeticHereditaryNaturalitySetup.worker_table (transport P)) op xs (source_worker_cover G P HM) (source_syntax_include G P HM) (ArithmeticHereditaryNormalSetup.original_model G (source P) (source_conditions G P HM)) (ArithmeticHereditaryNaturalitySetup.original_model G (transport P) (transport_conditions G P HM)) (ArithmeticHereditaryNormalSetup.worker_model G (source P) (source_conditions G P HM)) (ArithmeticHereditaryNaturalitySetup.worker_model G (transport P) (transport_conditions G P HM)) HF). Defined.
Definition export_destination G P op xs (HM:derives G (conditions P)) (HF:derives G (fact (ArithmeticHereditaryNaturalitySetup.worker_table (transport P)) (Succ (ArithmeticHereditaryNaturalitySetup.worker_bound (transport P))) (slot op) xs)) : derives G (fact (destination_table P) (Succ (destination_bound P)) (slot op) xs).
Proof. exact (ArithmeticHereditaryCarrier.two_model_fact G (ArithmeticHereditaryNaturalitySetup.worker_bound (transport P)) (destination_bound P) (ArithmeticHereditaryNaturalitySetup.syntax_bound (transport P)) (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) (ArithmeticHereditaryNaturalitySetup.syntax_table (transport P)) (ArithmeticHereditaryNaturalitySetup.completion_table (transport P)) (ArithmeticHereditaryNaturalitySetup.worker_table (transport P)) (destination_table P) op xs (destination_cover G P HM) (completion_include G P HM) (ArithmeticHereditaryNaturalitySetup.original_model G (transport P) (transport_conditions G P HM)) (ArithmeticHereditaryNaturalitySetup.completion_model G (transport P) (transport_conditions G P HM)) (ArithmeticHereditaryNaturalitySetup.worker_model G (transport P) (transport_conditions G P HM)) (destination_model G P HM) HF). Defined.
Definition shift_cover G P (HM:derives G (conditions P)) : derives G
 (Le (ArithmeticPolynomialWorkerOutput.shift_limit (scope_bound P)) (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P))).
Proof. exact (scope_completion_cover G P HM). Defined.
Definition source_log_bound G P (HM:derives G (conditions P)) : derives G (Le (worker_bound P) (Exp (log_bound P))).
Proof. eapply transitive;[apply extend_right|exact (source_envelope G P HM)]. Defined.
Definition source_normal_scope G P n t (HM:derives G (conditions P))
 (BN:derives G (Le n (worker_bound P))) (BT:derives G (Le t (worker_bound P)))
 (HN:derives G (normal P n t)) : derives G (fact (scope_table P) (Succ (scope_bound P)) Scope [n;t]).
Proof. exact (ArithmeticPolynomialWorkerScope.from_normal G (source P) (worker_bound P) (scope_bound P) (scope_table P)
 n t (source_conditions G P HM) (scope_model G P HM) (source_scope_cover G P HM) BN BT HN). Defined.
Definition state_bound G P n E F (HM:derives G (conditions P)) (HS:derives G (rooted P n E F)) : derives G (Le F (range_bound P)).
Proof.
 pose proof (ArithmeticWorkerRootState.envelope_bound G (lifts P) (worker_bound P) (root_exponent P)
 (ArithmeticHereditaryNaturalitySetup.syntax_bound (transport P)) (ArithmeticHereditaryNaturalitySetup.syntax_table (transport P))
 (range_bound P) (ArithmeticHereditaryNaturalitySetup.worker_table (transport P)) n E F (log_bound P)
 (lift_conditions G P HM) (ArithmeticHereditaryNaturalitySetup.worker_model G (transport P) (transport_conditions G P HM))
 (source_log_bound G P HM) HS) as HF.
 assert (HB:derives G (envelope (level 4 (ArithmeticSourceDepthExport.budget (root_exponent P) (log_bound P))) F)).
 { eapply enlarge;[eapply transitive;[apply extend_left|apply level_increases]|exact HF]. }
 eapply transitive;[|exact (root_shift_worker_cover G P HM)].
 eapply transitive;[apply extend_right|exact HB].
Defined.
Definition state_next G P n E F X (HM:derives G (conditions P))
 (BN:derives G (Le n (worker_bound P))) (BX:derives G (Le (ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax.lifted X) (worker_bound P)))
 (HX:derives G (fact (ArithmeticHereditaryNormalSetup.worker_table (source P)) (Succ (worker_bound P)) (slot EnvShift) [E;X]))
 (HS:derives G (rooted P n E F)) : derives G (ArithmeticWorkerRootStep.step (lifts P) (worker_bound P) (root_exponent P)
 (range_bound P) (ArithmeticHereditaryNaturalitySetup.worker_table (transport P)) n E F X).
Proof.
 eapply ArithmeticWorkerRootStep.construct;
 [exact (lift_conditions G P HM)|exact (ArithmeticHereditaryNaturalitySetup.original_model G (transport P) (transport_conditions G P HM))|
 exact (ArithmeticHereditaryNaturalitySetup.worker_model G (transport P) (transport_conditions G P HM))|
 exact (root_shift_syntax_cover G P HM)|exact (root_shift_worker_cover G P HM)|exact (lift_depth_cover G P HM)|
 exact (source_lift_original_cover G P HM)|exact (source_lift_worker_cover G P HM)|exact (numeric_zero_cover G P HM)|
 exact (source_variable_cover G P HM)|exact (source_lift_scope_cover G P HM)|exact (source_log_bound G P HM)|
 exact BX|exact (export_source G P EnvShift _ HM HX)|exact BN|exact HS].
Defined.
End ArithmeticBoundedWorkerOperations.
Print Assumptions ArithmeticBoundedWorkerOperations.export_source.
Print Assumptions ArithmeticBoundedWorkerOperations.state_bound.
Print Assumptions ArithmeticBoundedWorkerOperations.state_next.
