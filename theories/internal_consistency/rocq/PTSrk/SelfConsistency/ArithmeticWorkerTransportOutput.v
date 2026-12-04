(** Tighten every newly assembled output using its ORIGINAL source code.
    The small source-scope model is independent of the larger transport model.
    The coarse construction bound is paid once; it is not iterated by binders. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticShiftEnvelopes ArithmeticShiftEnvelopeAgreement ArithmeticShiftConstructors ArithmeticHereditaryNaturalitySetup.
Module ArithmeticWorkerTransportOutput.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Definition output_limit B:=Exp (ArithmeticShiftEnvelopes.exponent B B).
Definition shift_limit B:=ArithmeticShiftEnvelopes.limit B.
Definition composite_limit P:=Add (Add (binary TPi (worker_bound P) (worker_bound P)) (binary TLam (worker_bound P) (worker_bound P))) (binary TApp (worker_bound P) (worker_bound P)).
Definition composite_query P:=invoke Shift [worker_bound P;worker_bound P;composite_limit P].
Lemma output_limit_rename B f : rename_term f (output_limit B)=output_limit (rename_term f B).
Proof. unfold output_limit;cbn [rename_term];rewrite ArithmeticShiftEnvelopes.exponent_rename;reflexivity. Qed.
Lemma shift_limit_rename B f : rename_term f (shift_limit B)=shift_limit (rename_term f B).
Proof. unfold shift_limit;rewrite ArithmeticShiftEnvelopes.limit_rename;reflexivity. Qed.
Lemma composite_limit_rename P f : rename_term f (composite_limit P)=composite_limit (rename_parameters f P).
Proof. unfold composite_limit;cbn [rename_term];rewrite !binary_rename;reflexivity. Qed.
Lemma composite_query_rename P f : rename_term f (composite_query P)=composite_query (rename_parameters f P).
Proof. unfold composite_query;rewrite invoke_rename;cbn [map];rewrite composite_limit_rename;reflexivity. Qed.
Definition base_to_worker G P B (BW:derives G (Le (output_limit B) (worker_bound P))) : derives G (Le B (worker_bound P)).
Proof. eapply transitive;[|exact BW];eapply transitive;[apply extend_right|apply ArithmeticShiftEnvelopes.field_envelope,reflexive]. Defined.
Definition source_field G P B R n t j (BW:derives G (Le (output_limit B) (worker_bound P)))
 (HS:derives G (fact R (Succ B) Scope [n;t])) : derives G (Le (nth j [n;t] Zero) (worker_bound P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G R (Succ B) Scope [n;t] j HS)|apply base_to_worker;exact BW]. Defined.
Definition output_bound G P B R n k t u (HM:derives G (conditions P))
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HC:derives G (Le (shift_limit B) (completion_bound P))) (BW:derives G (Le (output_limit B) (worker_bound P)))
 (HK:derives G (Le k n)) (HS:derives G (fact R (Succ B) Scope [n;t]))
 (HU:derives G (shifted P k t u)) : derives G (Le u (worker_bound P)).
Proof.
 eapply transitive;[|exact BW];eapply transitive;[apply extend_right|].
 exact (ArithmeticShiftEnvelopeAgreement.common_bound G B R (completion_bound P) (completion_table P) n k t u
 MR (completion_model G P HM) HC HK HS HU).
Defined.
Definition binary_upper G P q x y (BX:derives G (Le x (worker_bound P))) (BY:derives G (Le y (worker_bound P))) :
 derives G (Le (binary (tag q) x y) (composite_limit P)).
Proof.
 eapply transitive;[unfold binary;apply pair_monotone;[apply reflexive|apply pair_monotone;[exact BX|exact BY]]|].
 destruct q;cbn [tag];unfold composite_limit.
 - eapply transitive;[apply extend_right|apply extend_right].
 - eapply transitive;[apply extend_left|apply extend_right].
 - apply extend_left.
Defined.
Definition composite_shift G P B R q n k a b x y (HM:derives G (conditions P))
 (CC:derives G (Le (composite_query P) (completion_bound P))) (BW:derives G (Le (output_limit B) (worker_bound P)))
 (HK:derives G (Le k n)) (HS:derives G (fact R (Succ B) Scope [n;binary (tag q) a b]))
 (BX:derives G (Le x (worker_bound P))) (BY:derives G (Le y (worker_bound P)))
 (HX:derives G (shifted P k a x)) (HY:derives G (shifted P (next q k) b y)) :
 derives G (shifted P k (binary (tag q) a b) (binary (tag q) x y)).
Proof.
 eapply ArithmeticShiftConstructors.node;[exact (completion_model G P HM)|exact HX|exact HY|].
 eapply transitive;[|exact CC];apply pair_monotone;[apply reflexive|].
 apply pair_monotone;[eapply transitive;[exact HK|exact (source_field G P B R n _ 0 BW HS)]|].
 apply pair_monotone;[exact (source_field G P B R n _ 1 BW HS)|].
 apply pair_monotone;[exact (binary_upper G P q x y BX BY)|apply reflexive].
Defined.
End ArithmeticWorkerTransportOutput.
Print Assumptions ArithmeticWorkerTransportOutput.output_bound.
Print Assumptions ArithmeticWorkerTransportOutput.composite_shift.
