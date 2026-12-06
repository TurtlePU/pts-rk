(** Acyclic worker carriers. Compute data bounds before the larger model
    helpers; no helper carrier feeds back into the constructed data bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentBounds
 ArithmeticBoundedWorkerSetup ArithmeticPolynomialWorkerScope ArithmeticWorkerRootBounds ArithmeticWorkerRootReset
 ArithmeticSourceDepthExport ArithmeticPairSquaring ArithmeticPairEnvelope ArithmeticCallEnvelope
 ArithmeticBetaRootResources ArithmeticIdentityLogarithmicBounds ArithmeticSingleEnvironmentBounds
 ArithmeticEnvironmentShiftRecovery ArithmeticPolynomialEnvironmentScopeRecovery ArithmeticPolynomialShiftSyntax
 ArithmeticInterchangeCarrier ArithmeticEnvironmentMapSetup ArithmeticEnvironmentAlignmentSetup ArithmeticEnvironmentLookupShiftConstruction.
Module ArithmeticBoundedWorkerLimits.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition source_size Q:=ArithmeticHereditaryNormalSetup.worker_bound Q.
Definition scope_limit Q:=ArithmeticPolynomialWorkerScope.capacity (source_size Q).
Definition root_exponent L:=ArithmeticWorkerRootReset.root_exponent (ArithmeticPairEnvelope.next L) L.
Definition root_data Q L:=ArithmeticBetaRootResources.data L (ArithmeticPairSquaring.square (source_size Q)).
Definition data_worker Q L:=Add (Succ (Succ (source_size Q))) (Add (ArithmeticPairSquaring.square (scope_limit Q)) (Add (Exp (ArithmeticCallEnvelope.level 4 (ArithmeticSourceDepthExport.budget (root_exponent L) L))) (Add (ArithmeticWorkerRootBounds.source_worker (source_size Q)) (Add (ArithmeticWorkerRootBounds.scope_head (source_size Q)) (Add (ArithmeticSingleEnvironmentBounds.limit (root_data Q L)) (Exp (ArithmeticCallEnvelope.level 4 (root_exponent L)))))))).
Definition syntax_limit Q L:=Add (ArithmeticHereditaryNormalSetup.syntax_bound Q) (Add (ArithmeticEnvironmentShiftRecovery.syntax_limit (data_worker Q L)) (Add (ArithmeticWorkerRootBounds.source_original (source_size Q)) (Add (invoke Natural [Zero;Zero]) (Add (ArithmeticWorkerRootBounds.variable_head (source_size Q)) (Add (Exp (ArithmeticIdentityLogarithmicBounds.logarithm L)) (Add (ArithmeticPolynomialShiftSyntax.capacity (source_size Q) (source_size Q)) (ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit (data_worker Q L)))))))).
Definition lift_base Q L:=Add (syntax_limit Q L) (Succ (Succ (source_size Q))).
Definition lift_offset Q L:=ArithmeticIteratedEnvironmentBounds.offset_limit (lift_base Q L).
Definition lift_map Q L:=ArithmeticIteratedEnvironmentBounds.map_limit (lift_base Q L) (data_worker Q L).
Definition lift_completion Q L:=ArithmeticIteratedEnvironmentBounds.completion_limit (lift_base Q L) (data_worker Q L).
Definition lift_append Q L:=ArithmeticIteratedEnvironmentBounds.append_limit (lift_base Q L) (data_worker Q L).
Definition lift_target Q L:=ArithmeticIteratedEnvironmentBounds.target_limit (lift_base Q L) (data_worker Q L).
Definition composite_query Q L:=invoke Shift [data_worker Q L;data_worker Q L;
 Add (Add (binary TPi (data_worker Q L) (data_worker Q L)) (binary TLam (data_worker Q L) (data_worker Q L)))
 (binary TApp (data_worker Q L) (data_worker Q L))].
Definition completion_limit Q L:=Add (syntax_limit Q L) (Add (scope_limit Q) (Add (ArithmeticInterchangeCarrier.limit (data_worker Q L)) (Add (invoke Natural [Zero;Zero]) (Add (composite_query Q L) (invoke Scope [data_worker Q L;data_worker Q L]))))).
Definition map_limit Q L:=Add (ArithmeticEnvironmentMapSetup.map_limit (data_worker Q L)) (ArithmeticEnvironmentAlignmentSetup.limit (data_worker Q L)).
Definition lookup_limit Q L:=ArithmeticEnvironmentLookupShiftConstruction.limit (data_worker Q L).
Definition destination Q L:=Add (data_worker Q L) (Add (lookup_limit Q L) (Add (query Replace [data_worker Q L;data_worker Q L;data_worker Q L;data_worker Q L;data_worker Q L]) (Add (query Apply [data_worker Q L;data_worker Q L;data_worker Q L;data_worker Q L;data_worker Q L]) (query SubstituteForm [data_worker Q L;data_worker Q L;data_worker Q L;data_worker Q L;data_worker Q L;data_worker Q L])))).
Definition model_limit Q L:=Add (scope_limit Q) (Add (lift_base Q L) (Add (data_worker Q L) (Add (lift_offset Q L) (Add (lift_map Q L) (Add (lift_completion Q L) (Add (lift_append Q L) (Add (lift_target Q L) (Add (syntax_limit Q L) (Add (completion_limit Q L) (Add (map_limit Q L) (Add (lookup_limit Q L) (destination Q L)))))))))))).
Definition lift_instance Q L R1 T1 A O S U M F V I:=ArithmeticIteratedEnvironmentBounds.instance (lift_base Q L) (data_worker Q L) R1 T1 A O S U M F V I.
Definition transport_instance Q L R2 T2 S2 M2 U2:=ArithmeticHereditaryNaturalitySetup.HereditaryNaturalityParameters
 (syntax_limit Q L) (data_worker Q L) (completion_limit Q L) (map_limit Q L) R2 T2 S2 M2 (lookup_limit Q L) U2.
Definition instance Q L R0 R1 T1 A O S U M F V I R2 T2 S2 M2 U2 V2:=ArithmeticBoundedWorkerSetup.BoundedWorkerParameters
 Q (transport_instance Q L R2 T2 S2 M2 U2) (lift_instance Q L R1 T1 A O S U M F V I)
 (scope_limit Q) R0 (destination Q L) V2 L.
Ltac sum_cover := first [apply reflexive|lazymatch goal with
 | |-derives ?G (Le ?a (Add ?b ?c)) => first
   [refine (transitive G a b (Add b c) _ (extend_right G b c));sum_cover
   |refine (transitive G a c (Add b c) _ (extend_left G b c));sum_cover]
 end].
Definition data_cover_0 G Q L : derives G (Le (Succ (Succ (source_size Q))) (data_worker Q L)).
Proof. unfold data_worker;sum_cover. Defined.
Definition data_cover_1 G Q L : derives G (Le (ArithmeticPairSquaring.square (scope_limit Q)) (data_worker Q L)).
Proof. unfold data_worker;sum_cover. Defined.
Definition data_cover_2 G Q L : derives G (Le (Exp (ArithmeticCallEnvelope.level 4 (ArithmeticSourceDepthExport.budget (root_exponent L) L))) (data_worker Q L)).
Proof. unfold data_worker;sum_cover. Defined.
Definition data_cover_3 G Q L : derives G (Le (ArithmeticWorkerRootBounds.source_worker (source_size Q)) (data_worker Q L)).
Proof. unfold data_worker;sum_cover. Defined.
Definition data_cover_4 G Q L : derives G (Le (ArithmeticWorkerRootBounds.scope_head (source_size Q)) (data_worker Q L)).
Proof. unfold data_worker;sum_cover. Defined.
Definition data_cover_5 G Q L : derives G (Le (ArithmeticSingleEnvironmentBounds.limit (root_data Q L)) (data_worker Q L)).
Proof. unfold data_worker;sum_cover. Defined.
Definition data_cover_6 G Q L : derives G (Le (Exp (ArithmeticCallEnvelope.level 4 (root_exponent L))) (data_worker Q L)).
Proof. unfold data_worker;sum_cover. Defined.
Definition syntax_cover_0 G Q L : derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound Q) (syntax_limit Q L)).
Proof. unfold syntax_limit;sum_cover. Defined.
Definition syntax_cover_1 G Q L : derives G (Le (ArithmeticEnvironmentShiftRecovery.syntax_limit (data_worker Q L)) (syntax_limit Q L)).
Proof. unfold syntax_limit;sum_cover. Defined.
Definition syntax_cover_2 G Q L : derives G (Le (ArithmeticWorkerRootBounds.source_original (source_size Q)) (syntax_limit Q L)).
Proof. unfold syntax_limit;sum_cover. Defined.
Definition syntax_cover_3 G Q L : derives G (Le (invoke Natural [Zero;Zero]) (syntax_limit Q L)).
Proof. unfold syntax_limit;sum_cover. Defined.
Definition syntax_cover_4 G Q L : derives G (Le (ArithmeticWorkerRootBounds.variable_head (source_size Q)) (syntax_limit Q L)).
Proof. unfold syntax_limit;sum_cover. Defined.
Definition syntax_cover_5 G Q L : derives G (Le (Exp (ArithmeticIdentityLogarithmicBounds.logarithm L)) (syntax_limit Q L)).
Proof. unfold syntax_limit;sum_cover. Defined.
Definition syntax_cover_6 G Q L : derives G (Le (ArithmeticPolynomialShiftSyntax.capacity (source_size Q) (source_size Q)) (syntax_limit Q L)).
Proof. unfold syntax_limit;sum_cover. Defined.
Definition syntax_cover_7 G Q L : derives G (Le (ArithmeticPolynomialEnvironmentScopeRecovery.syntax_limit (data_worker Q L)) (syntax_limit Q L)).
Proof. unfold syntax_limit;sum_cover. Defined.
Definition completion_cover_0 G Q L : derives G (Le (syntax_limit Q L) (completion_limit Q L)).
Proof. unfold completion_limit;sum_cover. Defined.
Definition completion_cover_1 G Q L : derives G (Le (scope_limit Q) (completion_limit Q L)).
Proof. unfold completion_limit;sum_cover. Defined.
Definition completion_cover_2 G Q L : derives G (Le (ArithmeticInterchangeCarrier.limit (data_worker Q L)) (completion_limit Q L)).
Proof. unfold completion_limit;sum_cover. Defined.
Definition completion_cover_3 G Q L : derives G (Le (invoke Natural [Zero;Zero]) (completion_limit Q L)).
Proof. unfold completion_limit;sum_cover. Defined.
Definition completion_cover_4 G Q L : derives G (Le (composite_query Q L) (completion_limit Q L)).
Proof. unfold completion_limit;sum_cover. Defined.
Definition completion_cover_5 G Q L : derives G (Le (invoke Scope [data_worker Q L;data_worker Q L]) (completion_limit Q L)).
Proof. unfold completion_limit;sum_cover. Defined.
Definition destination_cover_0 G Q L : derives G (Le (data_worker Q L) (destination Q L)).
Proof. unfold destination;sum_cover. Defined.
Definition destination_cover_1 G Q L : derives G (Le (lookup_limit Q L) (destination Q L)).
Proof. unfold destination;sum_cover. Defined.
Definition destination_cover_2 G Q L : derives G (Le (query Replace [data_worker Q L;data_worker Q L;data_worker Q L;data_worker Q L;data_worker Q L]) (destination Q L)).
Proof. unfold destination;sum_cover. Defined.
Definition destination_cover_3 G Q L : derives G (Le (query Apply [data_worker Q L;data_worker Q L;data_worker Q L;data_worker Q L;data_worker Q L]) (destination Q L)).
Proof. unfold destination;sum_cover. Defined.
Definition destination_cover_4 G Q L : derives G (Le (query SubstituteForm [data_worker Q L;data_worker Q L;data_worker Q L;data_worker Q L;data_worker Q L;data_worker Q L]) (destination Q L)).
Proof. unfold destination;sum_cover. Defined.
Definition lift_base_cover G Q L : derives G (Le (syntax_limit Q L) (lift_base Q L)).
Proof. apply extend_right. Defined.
Definition lift_depth_cover G Q L : derives G (Le (Succ (Succ (source_size Q))) (lift_base Q L)).
Proof. apply extend_left. Defined.
Definition map_cover G Q L : derives G (Le (ArithmeticEnvironmentMapSetup.map_limit (data_worker Q L)) (map_limit Q L)).
Proof. apply extend_right. Defined.
Definition alignment_cover G Q L : derives G (Le (ArithmeticEnvironmentAlignmentSetup.limit (data_worker Q L)) (map_limit Q L)).
Proof. apply extend_left. Defined.
End ArithmeticBoundedWorkerLimits.
Print Assumptions ArithmeticBoundedWorkerLimits.data_cover_2.
Print Assumptions ArithmeticBoundedWorkerLimits.lift_base_cover.
