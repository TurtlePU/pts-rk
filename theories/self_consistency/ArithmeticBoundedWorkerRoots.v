(** Beta roots for the complete worker induction. Recover the actual source
    Push scope, use its arity for the logarithmic identity bound, and construct
    the destination root without importing the iteration helper carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticStructuralCallBounds ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticPolynomialShiftEnvelope ArithmeticPairSquaring ArithmeticShiftPolynomial
 ArithmeticPolynomialShiftSyntax ArithmeticPolynomialEnvironmentBounds ArithmeticScopePolynomialRecovery ArithmeticPushScopeRecovery
 ArithmeticPolynomialWorkerSmallScope ArithmeticWorkerRootBounds ArithmeticWorkerRootReset
 ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax ArithmeticBoundedWorkerOperations.
Module ArithmeticBoundedWorkerRoots.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticBoundedWorkerSetup.ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax.ArithmeticBoundedWorkerSyntax
 ArithmeticBoundedWorkerOperations.ArithmeticBoundedWorkerOperations.
Definition original P:=ArithmeticHereditaryNaturalitySetup.syntax_bound (transport P).
Definition original_table P:=ArithmeticHereditaryNaturalitySetup.syntax_table (transport P).
Definition target_table P:=ArithmeticHereditaryNaturalitySetup.worker_table (transport P).
Definition original_model G P (HM:derives G (conditions P)) : derives G (model (original P) (original_table P) (Succ (original P))).
Proof. exact (ArithmeticHereditaryNaturalitySetup.original_model G (transport P) (transport_conditions G P HM)). Defined.
Definition target_model G P (HM:derives G (conditions P)) : derives G
 (ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.model (range_bound P) (original_table P) (Succ (original P)) (target_table P) (Succ (range_bound P))).
Proof. exact (ArithmeticHereditaryNaturalitySetup.worker_model G (transport P) (transport_conditions G P HM)). Defined.
Definition shift_capacity G P n u (HM:derives G (conditions P))
 (BN:derives G (Le n (worker_bound P))) (BU:derives G (Le u (worker_bound P))) :
 derives G (Le (ArithmeticPolynomialShiftSyntax.capacity n u) (original P)).
Proof. exact (ArithmeticPolynomialEnvironmentBounds.shift_cover G (worker_bound P) (original P) n u (beta_shift_cover G P HM) BN BU). Defined.
Definition input_scope G P n u (HM:derives G (conditions P))
 (BN:derives G (Le n (worker_bound P))) (BU:derives G (Le u (worker_bound P)))
 (NU:derives G (normal P n u)) : derives G (fact (original_table P) (Succ (original P)) Scope [n;u]).
Proof.
 eapply ArithmeticScopePolynomialRecovery.recover;[exact (scope_model G P HM)|exact (original_model G P HM)|
 exact (shift_capacity G P n u HM BN BU)|exact (source_normal_scope G P n u HM BN BU NU)|apply ArithmeticPolynomialShiftSyntax.input_head].
Defined.
Definition source_scope G P n u E (HM:derives G (conditions P))
 (NU:derives G (normal P n u))
 (OP:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Push) [Zero;n;u;E])) :
 derives G (fact (target_table P) (Succ (range_bound P)) (slot EnvScope) [n;Succ n;E]).
Proof.
 pose proof (source_field G P Push _ 1 OP) as BN.
 pose proof (source_field G P Push _ 2 OP) as BU.
 pose proof (source_field G P Push _ 3 OP) as BE.
 eapply ArithmeticPushScopeRecovery.recover;[exact (original_model G P HM)|exact (target_model G P HM)|
 exact (original_model G P HM)|exact (target_model G P HM)|exact (beta_scope_cover G P HM)| |exact (input_scope G P n u HM BN BU NU)|exact (export_source G P Push _ HM OP)].
 eapply transitive;[|exact (source_lift_scope_cover G P HM)].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[apply successor_right;exact BN|]].
 apply pair_monotone;[apply successor_monotone;exact BN|apply pair_monotone;[exact BE|apply reflexive]].
Defined.
Definition shifted_scope G P n k u z (HM:derives G (conditions P))
 (BN:derives G (Le n (worker_bound P))) (BU:derives G (Le u (worker_bound P)))
 (NU:derives G (normal P n u)) (HK:derives G (Le k n)) (HZ:derives G (shifted P k u z)) :
 derives G (fact (original_table P) (Succ (original P)) Scope [Succ n;z]).
Proof.
 eapply ArithmeticPolynomialWorkerSmallScope.recover;[exact (scope_model G P HM)|exact (original_model G P HM)|
 exact (ArithmeticHereditaryNaturalitySetup.completion_model G (transport P) (transport_conditions G P HM))|
 exact (shift_capacity G P n u HM BN BU)|exact (completion_include G P HM)|exact HK|
 exact (source_normal_scope G P n u HM BN BU NU)|exact HZ].
Defined.
Definition construct G P n E k u z (HM:derives G (conditions P))
 (HK:derives G (Le k n)) (NU:derives G (normal P n u))
 (OP:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Push) [Zero;n;u;E]))
 (HZ:derives G (shifted P k u z)) : derives G
 (ArithmeticWorkerRootReset.certificate (lifts P) (worker_bound P) (next (log_bound P))
 (range_bound P) (target_table P) n E z (log_bound P)).
Proof.
 pose proof (source_field G P Push _ 1 OP) as BN.
 pose proof (source_field G P Push _ 2 OP) as BU.
 pose proof (source_field G P Push _ 3 OP) as BE.
 eapply ArithmeticWorkerRootReset.construct;
 [exact (lift_conditions G P HM)|exact (original_model G P HM)|exact (target_model G P HM)|
 exact (transport_root_syntax_cover G P HM)|exact (transport_root_worker_cover G P HM)|
 exact (beta_identity_cover G P HM)|exact (beta_worker_cover G P HM)|exact BE|exact (source_log_bound G P HM)|
 exact (source_scope G P n u E HM NU OP)| |exact (shifted_scope G P n k u z HM BN BU NU HK HZ)|].
 - eapply transitive;[exact (ArithmeticShiftPolynomial.bound G
     (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P))
     (ArithmeticHereditaryNaturalitySetup.completion_table (transport P)) u k z
     (ArithmeticHereditaryNaturalitySetup.completion_model G (transport P) (transport_conditions G P HM)) HZ)|].
   apply ArithmeticPairSquaring.monotone;exact BU.
 - apply ArithmeticPolynomialShiftEnvelope.square;exact (source_envelope G P HM).
Defined.
End ArithmeticBoundedWorkerRoots.
Print Assumptions ArithmeticBoundedWorkerRoots.source_scope.
Print Assumptions ArithmeticBoundedWorkerRoots.construct.
