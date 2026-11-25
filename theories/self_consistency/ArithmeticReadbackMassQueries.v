(** A derived normalized-model carrier for four-field readback queries.
    Raw term and context bounds remain explicit; certificate bounds follow
    from the internally proved mass envelope. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope
 ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier.
Module ArithmeticReadbackMassQueries.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier.

Definition field_limit C B:=Add B (code_limit C).
Definition exponent C B:=ambient (field_limit C B).
Definition normal_limit C B:=Exp (level 5 (exponent C B)).
Definition mass C H c s:=ArithmeticCertificateMassProgram.fact (carrier C) H c s.
Definition normal_model C B R m T:=ArithmeticNormalizedFacts.model (normal_limit C B) R m T (Succ (normal_limit C B)).
Definition readback C B T op n t c v:=ArithmeticNormalizedFacts.fact T (Succ (normal_limit C B)) op [n;t;c;v].
Definition supported C B H T op n t c v s:=And (mass C H c s) (readback C B T op n t c v).
Lemma normal_limit_rename C B f : rename_term f (normal_limit C B)=normal_limit (rename_term f C) (rename_term f B).
Proof.
 unfold normal_limit,exponent,ambient,field_limit;cbn [rename_term];rewrite level_rename,exponent_rename;
 cbn [rename_term];rewrite code_limit_rename;reflexivity.
Qed.
Lemma normal_limit_subst C B f : subst_term f (normal_limit C B)=normal_limit (subst_term f C) (subst_term f B).
Proof.
 unfold normal_limit,exponent,ambient,field_limit;cbn [subst_term];rewrite level_subst,exponent_subst;
 cbn [subst_term];rewrite code_limit_subst;reflexivity.
Qed.
Lemma supported_bounded C B H T op n t c v s : bounded (supported C B H T op n t c v s).
Proof. apply bounded_and;[apply ArithmeticCertificateMassProgram.fact_bounded|apply ArithmeticNormalizedFacts.fact_bounded]. Qed.
Lemma supported_rename C B H T op n t c v s f : rename_formula f (supported C B H T op n t c v s)=
 supported (rename_term f C) (rename_term f B) (rename_term f H) (rename_term f T) op
 (rename_term f n) (rename_term f t) (rename_term f c) (rename_term f v) (rename_term f s).
Proof.
 unfold supported,mass,readback;cbn [rename_formula];rewrite ArithmeticCertificateMassProgram.fact_rename,
 ArithmeticNormalizedFacts.fact_rename,carrier_rename;reflexivity.
Qed.
Lemma supported_subst C B H T op n t c v s f : subst_formula f (supported C B H T op n t c v s)=
 supported (subst_term f C) (subst_term f B) (subst_term f H) (subst_term f T) op
 (subst_term f n) (subst_term f t) (subst_term f c) (subst_term f v) (subst_term f s).
Proof.
 unfold supported,mass,readback;cbn [subst_formula];rewrite ArithmeticCertificateMassProgram.fact_subst.
 unfold ArithmeticNormalizedFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst,carrier_subst;reflexivity.
Qed.
Definition raw_envelope G C B t (HT:derives G (Le t B)) : derives G (envelope (exponent C B) t).
Proof.
 eapply enlarge;[|apply value_envelope].
 apply ArithmeticNumericSlack.ambient_monotone;eapply transitive;[exact HT|apply ArithmeticAdditionCancellation.extend_right].
Defined.
Definition mass_envelope G C B H c s (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (HF:derives G (mass C H c s)) (HS:derives G (Le s (mass_limit C))) :
 derives G (envelope (exponent C B) c).
Proof.
 eapply enlarge;[|apply value_envelope].
 apply ArithmeticNumericSlack.ambient_monotone;eapply transitive;[exact (fact_code G C H c s HM HF HS)|].
 apply ArithmeticDigitBounds.extend_left.
Defined.
Definition query_bound G C B H op n t c v s
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (HF:derives G (mass C H c s)) (HS:derives G (Le s (mass_limit C)))
 (HN:derives G (Le n B)) (HT:derives G (Le t B)) (HV:derives G (Le v B)) :
 derives G (Le (ArithmeticNormalizedProgram.query op [n;t;c;v]) (normal_limit C B)).
Proof.
 apply call_bound;[apply ambient_small|].
 split;[apply raw_envelope;exact HN|].
 split;[apply raw_envelope;exact HT|].
 split;[exact (mass_envelope G C B H c s HM HF HS)|].
 split;[apply raw_envelope;exact HV|exact tt].
Defined.
End ArithmeticReadbackMassQueries.
