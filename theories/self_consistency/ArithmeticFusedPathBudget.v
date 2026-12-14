(** The source-row stage pays for binder depth. Path edges independently
    charge their cumulative insertions against the physical horizon. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
 ArithmeticAdditionAssociativity ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticPairDeductions
 ArithmeticCheckerProgram ArithmeticCallBounds ArithmeticScopeCarrier ArithmeticHereditaryNormalSetup
 ArithmeticTypingRowDescent ArithmeticFusedZeroSelection ArithmeticFusedZeroBinderBudget
 ArithmeticFusedFutureSourceReserve ArithmeticFusedFutureMapChoice ArithmeticFusedFutureLiftedBudget
 ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext.
Module ArithmeticFusedPathBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.

Definition debit G g j : derives G (Eq (Add g (Succ j)) (Add (Succ g) j)).
Proof. eapply transitivity;[apply arithmetic,addition_successor|apply symmetry,ArithmeticSuccessorDeductions.left_successor]. Defined.

Definition descend G g j budget (old:derives G (Le (Add g (Succ j)) budget)) :
 derives G (Le (Add (Succ g) j) budget).
Proof. eapply left_equality;[apply debit|exact old]. Defined.

Definition vertex n base spent g := Eq n (Add (Add base spent) g).

Definition initial G base : derives G (vertex base base Zero Zero).
Proof. unfold vertex;apply symmetry;eapply transitivity;apply arithmetic,addition_zero. Defined.

Definition insert G n base spent g d (old:derives G (vertex n base spent g)) :
 derives G (vertex (Add n d) base (Add spent d) g).
Proof.
 unfold vertex in *.
 eapply transitivity;[apply addition;[exact old|apply eq_reflexivity]|].
 eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|].
 eapply transitivity;[apply addition;[apply eq_reflexivity|apply ArithmeticAdditionOrder.commutative]|].
 eapply transitivity;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
 apply addition;[apply ArithmeticAdditionAssociativity.associative|apply eq_reflexivity].
Defined.

Definition binder G n base spent g (old:derives G (vertex n base spent g)) :
 derives G (vertex (Succ n) base spent (Succ g)).
Proof. unfold vertex in *;eapply transitivity;[apply successor,old|apply symmetry,arithmetic,addition_successor]. Defined.

Definition source_carrier G O : derives G
 (Le (ArithmeticTypingRowDescent.carrier O) (ArithmeticFusedFutureBinderChoice.source O)).
Proof.
 pose (x:=ArithmeticFusedFutureSourceReserve.visible O).
 eapply transitive;[|exact (ArithmeticFusedFutureSourceReserve.scope G O)].
 eapply transitive with (t:=Succ x);[apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticAdditionCancellation.extend_right|].
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;
   exact (ArithmeticCallBounds.field 0 [x;x] G)|apply ArithmeticPairDeductions.right_bound].
Defined.

Section Physical.
Variables (G:list formula) (s:setup) (v:frame) (w Z:term)
 (ready:ArithmeticFusedFutureFamilyContext.ready G s v w Z).

Definition horizon_width : derives G (Le (duration s) (width s)).
Proof.
 rewrite (ArithmeticFusedFutureFamilyContext.width_eq ready).
 unfold ArithmeticFusedFutureLiftedBudget.width,ArithmeticFusedZeroBinderBudget.data.
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right].
Defined.

Definition row_horizon : derives G (Le (ArithmeticTypingRowDescent.carrier (origin s)) (duration s)).
Proof.
 eapply transitive;[apply source_carrier|].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|
   exact (ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.TimeRoom)].
Defined.

Definition row_width : derives G (Le (ArithmeticTypingRowDescent.carrier (origin s)) (width s)).
Proof. exact (transitive _ _ _ _ row_horizon horizon_width). Defined.

Definition depth_bound n base spent g (at_vertex:derives G (vertex n base spent g))
 (root_small:derives G (Le base (width s))) (amount:derives G (Le spent (duration s)))
 (binders:derives G (Le g (width s))) : derives G (Le n (bound s)).
Proof.
 eapply left_equality;[eapply transitivity;[apply ArithmeticAdditionOrder.commutative|apply symmetry,at_vertex]|].
 eapply transitive with (t:=Add (width s) (Add (width s) (duration s))).
 - apply ArithmeticAdditionOrder.monotone;[exact binders|apply ArithmeticAdditionOrder.monotone;assumption].
 - rewrite (ArithmeticFusedFutureFamilyContext.bound_eq ready).
   unfold ArithmeticFusedFutureMapChoice.visible,ArithmeticFusedZeroSelection.sum;cbn [fold_right].
   apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionCancellation.extend_right.
Defined.

Definition staged_depth n base spent g j (at_vertex:derives G (vertex n base spent g))
 (root_small:derives G (Le base (width s))) (amount:derives G (Le spent (duration s)))
 (remaining:derives G (Le (Add g j) (ArithmeticTypingRowDescent.carrier (origin s)))) :
 derives G (Le n (bound s)).
Proof.
 eapply depth_bound;[exact at_vertex|exact root_small|exact amount|].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply transitive;[exact remaining|exact row_width].
Defined.
End Physical.
End ArithmeticFusedPathBudget.
Print Assumptions ArithmeticFusedPathBudget.descend.
Print Assumptions ArithmeticFusedPathBudget.insert.
Print Assumptions ArithmeticFusedPathBudget.binder.
Print Assumptions ArithmeticFusedPathBudget.row_width.
Print Assumptions ArithmeticFusedPathBudget.staged_depth.
