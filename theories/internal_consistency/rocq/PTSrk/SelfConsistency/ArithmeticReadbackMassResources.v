(** Instantiate the mass resource cap from bounded numeric inputs and the
    already proved count bound of the actual hereditary source model. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticMultiplicationOrder ArithmeticExponentLaws
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticNumeralDeductions ArithmeticWorkerWorkBounds
 ArithmeticWorkerWorkSyntax ArithmeticWorkerWorkBudget ArithmeticWorkerWorkTransport
 ArithmeticReadbackMassDegree ArithmeticReadbackMassBudget ArithmeticReadbackMassCarrier ArithmeticCertificateMassProgram.
Module ArithmeticReadbackMassResources.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticReadbackMassDegree.ArithmeticReadbackMassDegree ArithmeticReadbackMassBudget.ArithmeticReadbackMassBudget
 ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier.

Definition logarithm B:=Add (numeral 8) (Succ B).
Definition resource V B:=Mul (logarithm B) (degree (ArithmeticWorkerWorkBounds.maximum V)).
Lemma logarithm_rename B f : rename_term f (logarithm B)=logarithm (rename_term f B).
Proof. reflexivity. Qed.
Lemma logarithm_subst B f : subst_term f (logarithm B)=logarithm (subst_term f B).
Proof. reflexivity. Qed.
Lemma resource_rename V B f : rename_term f (resource V B)=resource (rename_term f V) (rename_term f B).
Proof. reflexivity. Qed.
Lemma resource_subst V B f : subst_term f (resource V B)=resource (subst_term f V) (subst_term f B).
Proof. reflexivity. Qed.
Definition logarithm_floor G B : derives G (Le (numeral 8) (logarithm B)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition logarithm_input G B c (HC:derives G (Le c B)) : derives G (Le (Succ c) (Exp (logarithm B))).
Proof.
 eapply transitive;[apply successor_monotone;exact HC|].
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|].
 apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower.
Defined.
Definition capacity G V B w (HW:derives G (Le w (ArithmeticWorkerWorkBounds.maximum V))) :
 derives G (Le (Mul (logarithm B) (degree w)) (resource V B)).
Proof. apply ArithmeticMultiplicationOrder.right_monotone,monotone;exact HW. Defined.
Definition source_capacity G V B R op xs w
 (HF:derives G (ArithmeticWorkerWorkSyntax.source_fact V R op xs))
 (HW:derives G (Le w (ArithmeticWorkerWorkBudget.budget (ArithmeticWorkerWorkSyntax.phase op V xs)))) :
 derives G (Le (Mul (logarithm B) (degree w)) (resource V B)).
Proof. apply capacity;exact (ArithmeticWorkerWorkTransport.work_bound G V R op xs w HF HW). Defined.
Definition output_budget G V B c w (HC:derives G (Le c B))
 (HW:derives G (Le w (ArithmeticWorkerWorkBounds.maximum V))) :
 derives G (Le (bound (logarithm B) w (Succ c)) (mass_limit (resource V B))).
Proof. apply global_bound;[apply logarithm_input;exact HC|apply capacity;exact HW]. Defined.
Definition resource_lower G V B : derives G (Le (logarithm B) (resource V B)).
Proof. apply factor_right,positive. Defined.
Definition initial_budget G V B c (HC:derives G (Le c B)) :
 derives G (Le (Succ c) (mass_limit (resource V B))).
Proof.
 eapply transitive;[apply logarithm_input;exact HC|].
 apply ArithmeticExponentLaws.monotone;eapply transitive;[apply resource_lower|].
 apply ArithmeticAdditionCancellation.extend_right.
Defined.
Definition initial G V B H c
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier (resource V B)) H))
 (HC:derives G (Le c B)) : derives G
 (ArithmeticCertificateMassProgram.fact (carrier (resource V B)) H c (Succ c)).
Proof. apply ArithmeticReadbackMassCarrier.opaque;[exact HM|apply initial_budget;exact HC]. Defined.
Definition constant_budget G V B : derives G (Le (numeral 256) (mass_limit (resource V B))).
Proof.
 eapply transitive;[exact (constant_floor G (logarithm B) (ArithmeticWorkerWorkBounds.maximum V) (logarithm_floor G B))|].
 apply ArithmeticExponentLaws.monotone,ArithmeticAdditionCancellation.extend_right.
Defined.
Definition tag_budget G V B tag : derives G (Le (Succ (atom tag)) (mass_limit (resource V B))).
Proof.
 eapply transitive;[|apply constant_budget].
 change (derives G (Le (numeral (S (tag_number tag))) (numeral 256))).
 apply ArithmeticNumeralDeductions.order;pose proof (tag_bound tag);lia.
Defined.
Definition tag G V B H q
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier (resource V B)) H)) :
 derives G (ArithmeticCertificateMassProgram.fact (carrier (resource V B)) H (atom q) (Succ (atom q))).
Proof. apply ArithmeticReadbackMassCarrier.opaque;[exact HM|apply tag_budget]. Defined.
End ArithmeticReadbackMassResources.
