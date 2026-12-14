(** A single derived carrier for all mass facts below a fixed resource cap.
    A constructor's code bound is proved before its fact is inserted. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticTreeCodes ArithmeticCallSyntax
 ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticQuoteEnvelopes ArithmeticCertificateMassProgram
 ArithmeticCertificateMassViews ArithmeticCertificateMassEnvelope ArithmeticCertificateMassBound.
Module ArithmeticReadbackMassCarrier.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCertificateMassProgram.ArithmeticCertificateMassProgram.

Definition mass_limit C:=Exp (Add C C).
Definition code_limit C:=Exp (ArithmeticQuoteEnvelopes.base (mass_limit C)).
Definition carrier C:=query (code_limit C) (mass_limit C).
Lemma mass_limit_rename C f : rename_term f (mass_limit C)=mass_limit (rename_term f C).
Proof. reflexivity. Qed.
Lemma mass_limit_subst C f : subst_term f (mass_limit C)=mass_limit (subst_term f C).
Proof. reflexivity. Qed.
Lemma code_limit_rename C f : rename_term f (code_limit C)=code_limit (rename_term f C).
Proof. unfold code_limit;cbn [rename_term];rewrite ArithmeticQuoteEnvelopes.base_rename;reflexivity. Qed.
Lemma code_limit_subst C f : subst_term f (code_limit C)=code_limit (subst_term f C).
Proof. reflexivity. Qed.
Lemma carrier_rename C f : rename_term f (carrier C)=carrier (rename_term f C).
Proof. unfold carrier,query;rewrite invoke_rename;cbn [List.map];rewrite code_limit_rename;reflexivity. Qed.
Lemma carrier_subst C f : subst_term f (carrier C)=carrier (subst_term f C).
Proof. unfold carrier,query;rewrite invoke_subst;cbn [List.map];rewrite code_limit_subst;reflexivity. Qed.
Definition code_bound G C c s (HS:derives G (Le s (mass_limit C)))
 (HE:derives G (ArithmeticCertificateMassEnvelope.holds s c)) :
 derives G (Le c (code_limit C)).
Proof.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 exact (ArithmeticCertificateMassEnvelope.monotone G s (mass_limit C) c HS HE).
Defined.
Definition head_bound G C c s (HS:derives G (Le s (mass_limit C)))
 (HE:derives G (ArithmeticCertificateMassEnvelope.holds s c)) :
 derives G (Le (query c s) (carrier C)).
Proof. apply ArithmeticCertificateMassViews.query_monotone;[eapply code_bound;eassumption|exact HS]. Defined.
Definition opaque G C H c (HM:derives G (model (carrier C) H))
 (HS:derives G (Le (Succ c) (mass_limit C))) :
 derives G (fact (carrier C) H c (Succ c)).
Proof.
 apply ArithmeticCertificateMassProgram.opaque;[exact HM|].
 apply head_bound;[exact HS|apply ArithmeticCertificateMassEnvelope.opaque].
Defined.
Definition pair G C H x y a b (HM:derives G (model (carrier C) H))
 (HA:derives G (fact (carrier C) H x a)) (HB:derives G (fact (carrier C) H y b))
 (HS:derives G (Le (Succ (Add a b)) (mass_limit C))) :
 derives G (fact (carrier C) H (pair_term x y) (Succ (Add a b))).
Proof.
 apply ArithmeticCertificateMassProgram.pair;[exact HM|exact HA|exact HB|].
 apply head_bound;[exact HS|].
 apply ArithmeticCertificateMassEnvelope.pair;
 [exact (ArithmeticCertificateMassBound.bound G (carrier C) H x a HM HA)|
  exact (ArithmeticCertificateMassBound.bound G (carrier C) H y b HM HB)].
Defined.
Definition fact_code G C H c s (HM:derives G (model (carrier C) H))
 (HF:derives G (fact (carrier C) H c s)) (HS:derives G (Le s (mass_limit C))) :
 derives G (Le c (code_limit C)).
Proof.
 apply (code_bound G C c s HS).
 exact (ArithmeticCertificateMassBound.bound G (carrier C) H c s HM HF).
Defined.
End ArithmeticReadbackMassCarrier.
