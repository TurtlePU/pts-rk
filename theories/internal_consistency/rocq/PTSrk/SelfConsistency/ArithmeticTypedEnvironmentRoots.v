(** Any actually scoped source environment supplies its own root state.
    The next full lift is constructed; no root representation is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCallBounds ArithmeticHereditaryProgram ArithmeticHereditaryCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticShiftEnvelopes ArithmeticSingleEnvironmentBounds ArithmeticIteratedEnvironmentSetup ArithmeticWorkerEnvironmentState
 ArithmeticWorkerEnvironmentStep ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionOperations.
Module ArithmeticTypedEnvironmentRoots.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup
 ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionOperations.ArithmeticWorkerConstructionOperations.
Definition syntax_cover G P (HM:derives G (conditions P)) : derives G
 (Le (ArithmeticHereditaryNormalSetup.syntax_bound (source P)) (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))).
Proof. eapply transitive;[exact (source_scope_include G P HM)|].
 eapply transitive;[apply ArithmeticShiftEnvelopes.carrier_bound|exact (root_shift_cover G P HM)]. Defined.
Definition worker_cover G P (HM:derives G (conditions P)) : derives G
 (Le (worker_bound P) (ArithmeticIteratedEnvironmentSetup.source_bound (lifts P))).
Proof. eapply transitive;[apply forget_successor,forget_successor;exact (lift_depth_cover G P HM)|].
 eapply transitive;[apply ArithmeticSingleEnvironmentBounds.source_capacity|exact (root_construction_cover G P HM)]. Defined.
Definition seed G P n k E (HM:derives G (conditions P))
 (HE:derives G (ArithmeticTypedEnvironmentSyntax.scoped (source P) n k E)) : derives G (rooted P n E).
Proof.
 eapply (ArithmeticWorkerEnvironmentState.seed G (lifts P) n n k E);[exact (lift_conditions G P HM)|].
 exact (ArithmeticHereditaryCarrier.two_model_fact G _ _ _ _ _ _ _ _ EnvScope [n;k;E]
 (worker_cover G P HM) (syntax_cover G P HM)
 (ArithmeticHereditaryNormalSetup.original_model G (source P) (source_conditions G P HM)) (root_original_model G P HM)
 (ArithmeticHereditaryNormalSetup.worker_model G (source P) (source_conditions G P HM)) (root_source_model G P HM) HE).
Defined.
Definition next G P n k E (HM:derives G (conditions P))
 (HE:derives G (ArithmeticTypedEnvironmentSyntax.scoped (source P) n k E)) : derives G (ArithmeticWorkerEnvironmentStep.step (lifts P) n E).
Proof. eapply state_next;[exact HM|exact (source_field G P EnvScope [n;k;E] 0 HE)|exact (seed G P n k E HM HE)]. Defined.
End ArithmeticTypedEnvironmentRoots.
Print Assumptions ArithmeticTypedEnvironmentRoots.next.
