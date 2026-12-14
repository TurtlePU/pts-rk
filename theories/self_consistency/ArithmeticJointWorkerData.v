(** Include actual destination queries, scope and context extension in the
    recursive data bound. Context data has an independent input envelope;
    no typing-helper carrier or table code is used as recursive data. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticTreeCodes
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticPolynomialShiftEnvelope ArithmeticPolynomialTermEnvelope
 ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticHereditaryProgram
 ArithmeticEnvironmentLookupShiftConstruction ArithmeticContextInsertionBounds ArithmeticBoundedWorkerLimits ArithmeticBoundedWorkerLimitActions
 ArithmeticBoundedWorkerDataEnvelope ArithmeticWorkerPolynomialIteration ArithmeticBoundedWorkerLogarithm.
Module ArithmeticJointWorkerData.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Import ArithmeticPairEnvelope.ArithmeticPairEnvelope.
Definition fields Q L C:=Add C (ArithmeticBoundedWorkerLimits.data_worker Q L).
Definition scope_query U:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [U;U;U].
Definition next_data Q L C:=Add (ArithmeticBoundedWorkerLimits.destination Q L)
 (Add (fields Q L C) (Add (binary GExtend (fields Q L C) (fields Q L C)) (scope_query (fields Q L C)))).
Definition logarithm L:=level 16 (ArithmeticBoundedWorkerDataEnvelope.logarithm L).
Lemma logarithm_subst L f : subst_term f (logarithm L)=logarithm (subst_term f L).
Proof. unfold logarithm;rewrite level_subst,ArithmeticBoundedWorkerDataEnvelope.logarithm_subst;reflexivity. Qed.
Lemma logarithm_rename L f : rename_term f (logarithm L)=logarithm (rename_term f L).
Proof. unfold logarithm;rewrite level_rename,ArithmeticBoundedWorkerDataEnvelope.logarithm_rename;reflexivity. Qed.
Lemma logarithm_degree : ArithmeticBoundedWorkerLogarithm.degree (logarithm (Var 0))=Some 64.
Proof. unfold logarithm;rewrite ArithmeticBoundedWorkerLogarithm.level_degree;apply ArithmeticBoundedWorkerLogarithm.logarithm_degree. Qed.
Definition source_log G L : derives G (Le L (ArithmeticBoundedWorkerDataEnvelope.logarithm L)).
Proof.
 unfold ArithmeticBoundedWorkerDataEnvelope.logarithm;eapply transitive;[|apply level_increases].
 unfold ArithmeticBoundedWorkerDataEnvelope.common_log;eapply transitive;[|apply extend_left].
 eapply transitive;[apply level_increases|apply extend_right].
Defined.
Definition destination G Q L (HL:derives G (Le (numeral 5) L))
 (HC:derives G (envelope L (ArithmeticBoundedWorkerLimits.source_size Q))) :
 derives G (envelope (level 12 (ArithmeticBoundedWorkerDataEnvelope.logarithm L)) (ArithmeticBoundedWorkerLimits.destination Q L)).
Proof.
 pose (p:=ArithmeticBoundedWorkerDataEnvelope.logarithm L).
 pose (D:=ArithmeticBoundedWorkerLimits.data_worker Q L).
 pose proof (ArithmeticBoundedWorkerDataEnvelope.envelope_bound G Q L HL HC) as HD.
 pose proof (ArithmeticWorkerPolynomialIteration.polynomial_small G L) as H5.
 assert (HD8:derives G (envelope (level 8 p) D)) by (eapply enlarge;[apply level_increases|exact HD]).
 assert (HG:derives G (envelope (level 8 p) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [D;D;D]))).
 { eapply enlarge;[apply ArithmeticPolynomialTermEnvelope.depth_monotone with (k:=4);lia|exact (call_envelope G p Positive [D;D;D] H5 (HD,(HD,(HD,tt))))]. }
 assert (HR:derives G (envelope (level 8 p) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [D;D;D;D;D]))).
 { eapply enlarge;[apply ArithmeticPolynomialTermEnvelope.depth_monotone with (k:=6);lia|exact (call_envelope G p Shift [D;D;D;D;D] H5 (HD,(HD,(HD,(HD,(HD,tt))))))]. }
 assert (HA:derives G (envelope (level 8 p) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Apply [D;D;D;D;D]))).
 { eapply enlarge;[apply ArithmeticPolynomialTermEnvelope.depth_monotone with (k:=6);lia|exact (call_envelope G p Substitute [D;D;D;D;D] H5 (HD,(HD,(HD,(HD,(HD,tt))))))]. }
 assert (HS:derives G (envelope (level 8 p) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.SubstituteForm [D;D;D;D;D;D]))).
 { eapply enlarge;[apply ArithmeticPolynomialTermEnvelope.depth_monotone with (k:=7);lia|exact (call_envelope G p Lookup [D;D;D;D;D;D] H5 (HD,(HD,(HD,(HD,(HD,(HD,tt)))))))]. }
 change (derives G (envelope (level 4 (level 8 p)) (Add D (Add
  (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [D;D;D]) (Add
  (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [D;D;D;D;D]) (Add
  (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Apply [D;D;D;D;D])
  (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.SubstituteForm [D;D;D;D;D;D]))))))).
 apply ArithmeticPolynomialShiftEnvelope.sum;[eapply enlarge;[apply (level_increases 3)|exact HD8]|].
 apply ArithmeticPolynomialShiftEnvelope.sum;[eapply enlarge;[apply (level_increases 2)|exact HG]|].
 apply ArithmeticPolynomialShiftEnvelope.sum;[eapply enlarge;[apply (level_increases 1)|exact HR]|].
 apply ArithmeticPolynomialShiftEnvelope.sum;assumption.
Defined.
Definition envelope_bound G Q L C (HL:derives G (Le (numeral 5) L))
 (HC:derives G (envelope L (ArithmeticBoundedWorkerLimits.source_size Q)))
 (HF:derives G (envelope L C)) : derives G (envelope (logarithm L) (next_data Q L C)).
Proof.
 pose (p:=ArithmeticBoundedWorkerDataEnvelope.logarithm L).
 pose (U:=fields Q L C).
 pose proof (ArithmeticWorkerPolynomialIteration.polynomial_small G L) as H5.
 assert (HU:derives G (envelope (next p) U)).
 { apply ArithmeticPolynomialShiftEnvelope.sum;
   [eapply enlarge;[apply source_log|exact HF]|exact (ArithmeticBoundedWorkerDataEnvelope.envelope_bound G Q L HL HC)]. }
 assert (H5U:derives G (Le (numeral 5) (next p))) by (eapply transitive;[exact H5|apply next_increases]).
 assert (HX:derives G (envelope (level 3 p) (binary GExtend U U))).
 { apply pair_envelope;[exact (ArithmeticContextInsertionBounds.context_tag G (next p) H5U)|exact (pair_envelope G (next p) U U HU HU)]. }
 assert (HS:derives G (envelope (level 5 p) (scope_query U))) by
  (exact (call_envelope G (next p) Maximum [U;U;U] H5U (HU,(HU,(HU,tt))))).
 pose proof (destination G Q L HL HC) as HD.
 unfold logarithm,next_data;fold p U.
 eapply enlarge;[apply ArithmeticPolynomialTermEnvelope.depth_monotone with (k:=15);lia|].
 change (derives G (envelope (level 3 (level 12 p)) (Add (ArithmeticBoundedWorkerLimits.destination Q L)
  (Add U (Add (binary GExtend U U) (scope_query U)))))).
 apply ArithmeticPolynomialShiftEnvelope.sum;[eapply enlarge;[apply (level_increases 2)|exact HD]|].
 apply ArithmeticPolynomialShiftEnvelope.sum.
 - change (derives G (envelope (level 13 p) U)).
   eapply enlarge;[exact (ArithmeticPolynomialTermEnvelope.depth_monotone 1 13 ltac:(lia) G p)|exact HU].
 - apply ArithmeticPolynomialShiftEnvelope.sum.
   + eapply enlarge;[exact (ArithmeticPolynomialTermEnvelope.depth_monotone 3 12 ltac:(lia) G p)|exact HX].
   + eapply enlarge;[exact (ArithmeticPolynomialTermEnvelope.depth_monotone 5 12 ltac:(lia) G p)|exact HS].
Defined.
End ArithmeticJointWorkerData.
Print Assumptions ArithmeticJointWorkerData.logarithm_degree.
Print Assumptions ArithmeticJointWorkerData.envelope_bound.
