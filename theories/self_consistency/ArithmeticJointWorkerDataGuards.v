(** The joint data recurrence covers the literal worker destination and
    binder context/scope queries. All are deductions in the original EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions
 ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup ArithmeticBoundedWorkerLimits ArithmeticBoundedWorkerLimitActions ArithmeticJointWorkerData.
Module ArithmeticJointWorkerDataGuards.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticJointWorkerData.ArithmeticJointWorkerData.
Lemma fields_rename Q L C f : rename_term f (fields Q L C)=fields
 (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (rename_term f L) (rename_term f C).
Proof. unfold fields;cbn [rename_term];rewrite ArithmeticBoundedWorkerLimitActions.data_worker_rename;reflexivity. Qed.
Lemma fields_subst Q L C f : subst_term f (fields Q L C)=fields
 (ArithmeticHereditaryNormalSetup.subst_parameters f Q) (subst_term f L) (subst_term f C).
Proof. unfold fields;cbn [subst_term];rewrite ArithmeticBoundedWorkerLimitActions.data_worker_subst;reflexivity. Qed.
Lemma scope_query_rename U f : rename_term f (scope_query U)=scope_query (rename_term f U).
Proof. unfold scope_query,ArithmeticHereditaryProgram.query;rewrite invoke_rename;reflexivity. Qed.
Lemma scope_query_subst U f : subst_term f (scope_query U)=scope_query (subst_term f U).
Proof. unfold scope_query,ArithmeticHereditaryProgram.query;rewrite invoke_subst;reflexivity. Qed.
Lemma next_data_rename Q L C f : rename_term f (next_data Q L C)=next_data
 (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (rename_term f L) (rename_term f C).
Proof. unfold next_data;cbn [rename_term];rewrite ArithmeticBoundedWorkerLimitActions.destination_rename,
 !fields_rename,binary_rename,scope_query_rename,!fields_rename;reflexivity. Qed.
Lemma next_data_subst Q L C f : subst_term f (next_data Q L C)=next_data
 (ArithmeticHereditaryNormalSetup.subst_parameters f Q) (subst_term f L) (subst_term f C).
Proof. unfold next_data;cbn [subst_term];rewrite ArithmeticBoundedWorkerLimitActions.destination_subst,
 !fields_subst,ArithmeticBoundedWorkerLimitActions.binary_subst,scope_query_subst,!fields_subst;reflexivity. Qed.
Definition destination G Q L C : derives G (Le (ArithmeticBoundedWorkerLimits.destination Q L) (next_data Q L C)).
Proof. apply extend_right. Defined.
Definition field_cover G Q L C : derives G (Le (fields Q L C) (next_data Q L C)).
Proof. eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition input G Q L C : derives G (Le C (next_data Q L C)).
Proof. eapply transitive;[apply extend_right|apply field_cover]. Defined.
Definition worker_data G Q L C : derives G (Le (ArithmeticBoundedWorkerLimits.data_worker Q L) (next_data Q L C)).
Proof. eapply transitive;[apply extend_left|apply field_cover]. Defined.
Definition context_capacity G Q L C : derives G (Le
 (binary GExtend (fields Q L C) (fields Q L C)) (next_data Q L C)).
Proof. eapply transitive;[apply extend_right|];eapply transitive;apply extend_left. Defined.
Definition scope_capacity G Q L C : derives G (Le (scope_query (fields Q L C)) (next_data Q L C)).
Proof. eapply transitive;[apply extend_left|];eapply transitive;apply extend_left. Defined.
Definition context G Q L C E A (HE:derives G (Le E C))
 (HA:derives G (Le A (ArithmeticBoundedWorkerLimits.data_worker Q L))) :
 derives G (Le (binary GExtend E A) (next_data Q L C)).
Proof.
 eapply transitive;[|apply context_capacity].
 apply pair_monotone;[apply reflexive|apply pair_monotone].
 - eapply transitive;[exact HE|apply extend_right].
 - eapply transitive;[exact HA|apply extend_left].
Defined.
Definition scope G Q L C n k E
 (HN:derives G (Le n (fields Q L C))) (HK:derives G (Le k (fields Q L C)))
 (HE:derives G (Le E (fields Q L C))) :
 derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;k;E]) (next_data Q L C)).
Proof.
 eapply transitive;[|apply scope_capacity].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HN|apply pair_monotone;[exact HK|apply pair_monotone;[exact HE|apply reflexive]]]].
Defined.
End ArithmeticJointWorkerDataGuards.
Print Assumptions ArithmeticJointWorkerDataGuards.context.
Print Assumptions ArithmeticJointWorkerDataGuards.scope.
