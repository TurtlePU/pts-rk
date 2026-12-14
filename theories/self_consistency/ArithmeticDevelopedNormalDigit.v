(** A normal digit in a genuine greedy history is the very value read at
    the original term. Both its normality and its reading may have been
    established outside the physical observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticNormalizedProgram ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer ArithmeticNormalReadIdentity
 ArithmeticDevelopedReadbackAgreement ArithmeticDevelopedReadbackHistory ArithmeticDevelopedReadback ArithmeticDevelopedReadbackFixed ArithmeticSourceModelWitnesses
 ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax ArithmeticBoundedDigits ArithmeticDomainSyntax.
Module ArithmeticDevelopedNormalDigit.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Definition identity G P Q n t d u (mp:derives G(conditions P))(mq:derives G(conditions Q))(nt:derives G(nf P n t))(r:derives G(read Q n t d u)):derives G(Eq t u).
Proof.
 eapply(ArithmeticDevelopedReadbackAgreement.together G P Q Zero _ mp mq);intros J f K m mk ip iq _.
 eapply(ArithmeticNormalReadIdentity.readback_identity J true(normal_bound K)(syntax_table K)(Succ(syntax_bound K))(normal_table K)(rn f n)(rn f t)(rn f d)(rn f u));[exact(normal_model _ _ mk)| |].
 - eapply ArithmeticTypedSourceTransfer.auxiliary;[exact ip|lift m nt ArithmeticHereditaryNormalSyntax.normal_rename].
 - eapply ArithmeticTypedSourceTransfer.auxiliary;[exact iq|lift m r ArithmeticTypedSourcePackets.read_rename].
Qed.
Theorem at_digit G P Q q n t end0 len L j z d u (mp:derives G(conditions P))(mq:derives G(conditions Q))(fq:derives G(fr q))
 (rd:derives G(read P n t d u))(h:derives G(hist(q 0)(q 5)n t end0 len L))(index:derives G(Le j len))
 (named:derives G(digit L(Succ(q 0))j z))(norm:derives G(nf Q n z)):derives G(Eq z u).
Proof.
 eapply(ArithmeticDevelopedReadbackHistory.at_digit G P true q n t end0 len L u d j z _ mp fq rd h index named);intros J f K m mk cert.
 eapply(ArithmeticDevelopedReadback.open_result J _ true (rn f n)(rn f z)(rn f d)(rn f u)_ cert);intros Y g e more _ reading.
 pose proof(more _ (m _ norm))as nz;rewrite !ArithmeticHereditaryNormalSyntax.normal_rename in nz.
 pose proof(more _ (m _ mq))as mz;rewrite !conditions_rename in mz.
 exact(identity Y _ (rename_parameters g K)(rn g(rn f n))(rn g(rn f z))e(rn g(rn f u))mz ltac:(lift more mk conditions_rename)nz reading).
Qed.
End ArithmeticDevelopedNormalDigit.
Print Assumptions ArithmeticDevelopedNormalDigit.at_digit.
