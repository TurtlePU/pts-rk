(** Numerical bounds for specialization of the actual frame family.
    Worker-table codes, storage and the selected insertion table are supplied
    by their bounded constructors; every other coordinate follows from the
    existing numerical frame and compact environment profile. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup
 ArithmeticJointFrameSyntax ArithmeticJointWorkerState ArithmeticJointWorkerReserve ArithmeticSupportedLiftReserve
 ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroFrameSyntax ArithmeticFusedFutureLiftedBudget
 ArithmeticFusedFutureFrameFamily.
Module ArithmeticFusedFutureFamilyBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameFamily.ArithmeticFusedFutureFrameFamily.
Local Abbreviation worker:=ArithmeticFusedZeroFrameSyntax.worker.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition data P:=ArithmeticJointWorkerReserve.data_limit (logarithm P) (horizon P).
Definition helpers P:=ArithmeticJointWorkerReserve.helper_limit (base P) (logarithm P) (horizon P) (horizon P).
Definition width P:=ArithmeticFusedFutureLiftedBudget.width (entry_size P) (horizon P).
Section Frame.
Variables (G:list formula) (P:family) (a:nat->term) (k C:term).
Hypothesis state0:derives G (state P a k C).
Definition numerical:derives G (ArithmeticJointWorkerState.state (worker a) (base P) (logarithm P) (horizon P)
 (a 8) (a 9) (a 10)).
Proof. do 2 eapply and_left;exact state0. Defined.
Definition within:derives G (Le (a 8) (horizon P)).
Proof. eapply and_left;eapply and_right;exact numerical. Defined.
Definition local_worker:derives G (Le (worker_bound (worker a)) (data P)).
Proof. eapply ArithmeticJointWorkerReserve.field_limit;[exact within|
 exact (ArithmeticJointWorkerState.logarithm _ _ _ _ _ _ _ _ numerical)|
 exact (ArithmeticJointWorkerState.worker _ _ _ _ _ _ _ _ numerical)]. Defined.
Definition local_data:derives G (Le (a 10) (data P)).
Proof. eapply ArithmeticJointWorkerReserve.field_limit;[exact within|
 exact (ArithmeticJointWorkerState.logarithm _ _ _ _ _ _ _ _ numerical)|
 exact (ArithmeticJointWorkerState.context _ _ _ _ _ _ _ _ numerical)]. Defined.
Definition local_clock:derives G (Le (a 9) (data P)).
Proof. eapply ArithmeticJointWorkerReserve.logarithm_limit;[exact within|
 exact (ArithmeticJointWorkerState.logarithm _ _ _ _ _ _ _ _ numerical)]. Defined.
Definition local_context:derives G (Le (a 13) (data P)).
Proof. eapply transitive;[|exact local_data].
 eapply and_left;do 3 eapply and_right;eapply and_left;exact state0. Defined.
Definition scopes:derives G (And (Le (a 12) (width P)) (And (Le k (width P))
 (And (Le (a 14) (width P)) (Le (entry_size P) (width P))))).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ state0))) as compact.
 eapply ArithmeticFusedZeroBinderBudget.fields;[field compact|exact within|apply reflexive].
Defined.
Definition fields
 (hb:derives G (Le (helpers P) (box P))) (db:derives G (Le (data P) (box P)))
 (ib:derives G (Le (horizon P) (box P))) (wb:derives G (Le (width P) (box P)))
 (tables:forall i,i<4->derives G (Le (nth i [a 4;a 5;a 6;a 7] Zero) (box P)))
 (storage:derives G (Le (a 11) (box P))) (insertion:derives G (Le (a 15) (box P))):
 forall i,i<16->derives G (Le (a i) (box P)).
Proof.
 pose proof (ArithmeticSupportedLiftReserve.helper_monotone G (base P) (logarithm P) (horizon P) (a 8) (horizon P) within) as hi.
 pose proof (ArithmeticJointWorkerState.helpers _ _ _ _ _ _ _ _ numerical) as hc.
 assert (hh:forall t,derives G (Le t (ArithmeticJointWorkerReserve.helper_limit (base P) (logarithm P) (horizon P) (a 8)))->derives G (Le t (box P)))
  by (intros t h;eapply transitive;[exact h|eapply transitive;[exact hi|exact hb]]).
 intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]] hi0;try lia.
 - apply hh;field hc.
 - apply hh;field hc.
 - eapply transitive;[exact local_worker|exact db].
 - apply hh;field hc.
 - exact (tables 0 ltac:(lia)).
 - exact (tables 1 ltac:(lia)).
 - exact (tables 2 ltac:(lia)).
 - exact (tables 3 ltac:(lia)).
 - eapply transitive;[exact within|exact ib].
 - eapply transitive;[exact local_clock|exact db].
 - eapply transitive;[exact local_data|exact db].
 - exact storage.
 - eapply transitive;[field scopes|exact wb].
 - eapply transitive;[exact local_context|exact db].
 - eapply transitive;[field scopes|exact wb].
 - exact insertion.
Defined.
End Frame.
End ArithmeticFusedFutureFamilyBounds.
Print Assumptions ArithmeticFusedFutureFamilyBounds.fields.
