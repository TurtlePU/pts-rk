(** Construct the original identity of length d already scoped at n+d,
    using the fixed original-input bound on the ambient length. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSuccessorDeductions ArithmeticExponentLaws ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticShiftEnvelopes ArithmeticCallBounds ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticVariableListBounds ArithmeticElementaryIdentitySyntax ArithmeticElementaryIdentityTotality ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax.
Module ArithmeticIteratedEnvironmentIdentity.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax.
Definition source_field G P n k E j (HF:derives G (source_scoped P n k E)) : derives G (Le (nth j [n;k;E] Zero) (source_bound P)).
Proof. apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (slot EnvScope) [n;k;E] j HF). Defined.
Definition length_cover G P n k E d (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (HF:derives G (source_scoped P n k E)) : derives G (Le (ArithmeticVariableListBounds.limit (Add n d)) (completion_bound P)).
Proof.
 pose proof (ArithmeticAdditionOrder.monotone G _ _ _ _ (source_field G P n k E 0 HF) HD) as HL.
 eapply transitive;[|exact (identity_cover G P HM)].
 unfold identity_limit,ArithmeticVariableListBounds.limit,ArithmeticVariableListBounds.exponent.
 apply ArithmeticExponentLaws.monotone,level_monotone,ArithmeticShiftEnvelopes.monotone;[apply successor_monotone;exact HL|exact HL].
Defined.
Definition construct G P n k E d (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (HF:derives G (source_scoped P n k E)) : derives G (ArithmeticElementaryIdentitySyntax.certificate (Add n d) (completion_bound P) (completion_worker P) (identity_table P) d).
Proof. exact (ArithmeticElementaryIdentityTotality.identity_at G (Add n d) (completion_bound P) (completion_table P) (completion_worker P) (identity_table P) d
 (original_model G P HM) (worker_model G P HM) (identity_model G P HM) (length_cover G P n k E d HM HD HF) (extend_left G n d)). Defined.
End ArithmeticIteratedEnvironmentIdentity.
Print Assumptions ArithmeticIteratedEnvironmentIdentity.construct.
