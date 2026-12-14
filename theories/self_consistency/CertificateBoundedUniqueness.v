(** Type comparison retains the parallel spans carried by the original
    certificates. Projection never rejoins an expanded sequential erasure.
    The bound is additive in support budgets and independent of term size. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateConversionBounds CertificateParallelSpans CertificateInversion
  CertificateSpanBudget.

Module CertificateBoundedUniqueness.
Import NativeProofCodes.NativeProofCodes
  CertificateConversionBounds.CertificateConversionBounds
  CertificateParallelSpans.CertificateParallelSpans
  CertificateInversion.CertificateInversion
  CertificateSpanBudget.CertificateSpanBudget.

Lemma span_sort_rigid n k a b : @span n k (𝓤 a) (𝓤 b) -> a = b.
Proof.
  intros [v [HA HB]]; apply sort_path in HA,HB; congruence.
Qed.

Theorem uniqueness n (p : Certificate n) : forall G q R S,
  check G p = true -> check G q = true -> subject p = subject q ->
  supported p R -> supported q S -> span (R+S) (type p) (type q).
Proof.
  induction p as [n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros G other R S HP HQ ES HPR HQR;
    pose proof (peel_correct _ other G HQ) as HC;
    destruct (peel_supported _ other G S HQ HQR) as [k [HK [HB HE]]];
    destruct (peel other) as [base link] eqn:EP;
    cbn [fst snd] in HC,HB,HE;
    destruct HC as [HC [HD [HS HL]]];
    rewrite <- HS in ES;
    replace (R+S) with ((R+(S-k))+k) by lia;
    (eapply span_transitive; [|exact HE]).
  - destruct base; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
    apply span_reflexive.
  - destruct base; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
    injection ES as EI; subst f.
    cbn [check] in HP,HC; apply term_eqb_correct in HP,HC.
    cbn [type]; rewrite <- HP, <- HC; apply span_reflexive.
  - destruct base; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
    injection ES as EA EB; subst t t0.
    cbn [check] in HP,HC; repeat rewrite andb_true_iff in HP,HC.
    destruct HP as [[[HP HQ'] MP] MQ], HC as [[[HC HD'] MC] MD].
    apply matchesb_correct in MP,MQ,MC,MD.
    destruct MP as [SP TP], MQ as [SQ TQ], MC as [SC TC], MD as [SD TD].
    cbn [supported] in HPR,HB; destruct HPR as [HPR HQR'], HB as [HBC HBD].
    assert (ESP : subject p = subject base1) by congruence.
    assert (ESQ : subject q = subject base2) by congruence.
    pose proof (IHp G base1 R (S-k) HP HC ESP HPR HBC) as HA.
    pose proof (IHq (G & A) base2 R (S-k) HQ' HD' ESQ HQR' HBD) as HB'.
    rewrite TP,TC in HA; rewrite TQ,TD in HB'.
    apply span_sort_rigid in HA,HB'; subst n0 n1; apply span_reflexive.
  - destruct base; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
    injection ES as EA ET; subst t0 t1.
    cbn [check] in HP,HC; repeat rewrite andb_true_iff in HP,HC.
    destruct HP as [[[HP HQ'] MP] MQ], HC as [[[HC HD'] MC] MD].
    apply matchesb_correct in MQ,MD; destruct MQ as [SQ TQ], MD as [SD TD].
    cbn [supported] in HPR,HB; destruct HPR as [HPR HQR'], HB as [HBC HBD].
    assert (ESQ : subject q = subject base2) by congruence.
    pose proof (IHq (G & A) base2 R (S-k) HQ' HD' ESQ HQR' HBD) as H.
    rewrite TQ,TD in H; cbn [type].
    exact (product_span _ 0 (R+(S-k)) _ _ _ _ (span_reflexive _ 0 A) H).
  - destruct base; cbn [subject] in ES; cbn [direct] in HD; try discriminate.
    injection ES as ET EU; subst t0 t1.
    cbn [check] in HP,HC; repeat rewrite andb_true_iff in HP,HC.
    destruct HP as [[[HP HQ'] MP] MQ], HC as [[[HC HD'] MC] MD].
    apply matchesb_correct in MP,MC; destruct MP as [SP TP], MC as [SC TC].
    cbn [supported] in HPR,HB; destruct HPR as [HPR HQR'], HB as [HBC HBD].
    assert (ESP : subject p = subject base1) by congruence.
    pose proof (IHp G base1 R (S-k) HP HC ESP HPR HBC) as H.
    rewrite TP,TC in H; apply product_projection in H; destruct H as [_ H].
    cbn [type]; exact (span_replace _ _ _ _ _ (fin_match u (@var nat n)) H).
  - cbn [check] in HP; repeat rewrite andb_true_iff in HP.
    destruct HP as [[[[[[HP HQ'] MP] MQ] HEC] HES] HET].
    apply matchesb_correct in MP; destruct MP as [SP TP].
    cbn [supported] in HPR; destruct HPR as [l [HL' [HPR [HQR' HSpan]]]].
    assert (ESP : subject p = subject base) by (cbn [subject] in ES; congruence).
    pose proof (IHp G base (R-l) (S-k) HP HC ESP HPR HB) as H.
    rewrite TP in H; cbn [type].
    replace (R+(S-k)) with (l+((R-l)+(S-k))) by lia.
    eapply span_transitive; [apply span_symmetric; exact HSpan | exact H].
Qed.

Corollary checked_uniqueness n G (p q : Certificate n) :
  check G p = true -> check G q = true -> subject p = subject q ->
  span (raw_budget p + raw_budget q) (type p) (type q).
Proof. intros HP HQ HS; eapply uniqueness; eauto using checked_supported. Qed.

End CertificateBoundedUniqueness.
Print Assumptions CertificateBoundedUniqueness.uniqueness.
Print Assumptions CertificateBoundedUniqueness.checked_uniqueness.
