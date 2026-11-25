(** Grade comparisons at the full-source boundary. These use the formation
    premises already present in PTSe and retained spans before expansion.
    They do not assume normalization or stability of arbitrary reducts. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificatePackets
  CertificateAdequacy CertificateClassifierErasure
  CertificateParallelSpans CertificateSpanBudget CertificateSpanPackets
  CertificateBoundedUniqueness ExplicitJudgments ExplicitSourceSize
  ExplicitCertificateCompiler ExplicitCompilerSpans.

Module ExplicitCompilerGradeCoherence.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  CertificateParallelSpans.CertificateParallelSpans CertificateSpanBudget.CertificateSpanBudget
  CertificateSpanPackets.CertificateSpanPackets ExplicitJudgments.ExplicitJudgments
  ExplicitSourceSize.ExplicitSourceSize ExplicitCertificateCompiler.ExplicitCertificateCompiler
  ExplicitCompilerSpans.ExplicitCompilerSpans.
Import CertificateClassifierErasure.CertificateClassifierErasure.

Lemma packet_type_comparison n G t A B
  (P : @CertificateFor n G t A) (Q : CertificateFor G t B) R S :
  budget P R -> budget Q S -> span (R+S) A B.
Proof.
  intros HP HQ; destruct (raw_checked P) as [CP [SP TP]],
    (raw_checked Q) as [CQ [SQ TQ]].
  rewrite <- TP, <- TQ; eapply CertificateBoundedUniqueness.CertificateBoundedUniqueness.uniqueness;
    try eassumption; congruence.
Qed.

Lemma packet_sort_agreement n G t a b
  (P : @CertificateFor n G t (𝓤 a)) (Q : CertificateFor G t (𝓤 b)) R S :
  budget P R -> budget Q S -> a=b.
Proof.
  intros HP HQ; apply (CertificateBoundedUniqueness.CertificateBoundedUniqueness.span_sort_rigid n (R+S)).
  exact (packet_type_comparison _ _ _ _ _ P Q R S HP HQ).
Qed.

Lemma parts_domain_supported n (p : Certificate n) : forall R,
  supported p R -> supported (fst (snd (snd (parts p)))) R.
Proof.
  induction p; intros R HR; cbn [parts fst snd]; try exact I.
  - exact (proj1 HR).
  - cbn [supported] in HR; destruct HR as [k [HK [HP _]]].
    eapply supported_mono; [apply IHp1; exact HP | lia].
Qed.

Lemma product_parts_domain_budget n G A B T (P : @CertificateFor n G (Π A B) T) R :
  budget P R -> budget (fst (projT2 (projT2 (product_parts P)))) R.
Proof.
  intro HP; pose proof (parts_domain_supported _ (raw P) R HP) as HB.
  rewrite (extract_parts _ (raw P) G A B (proj1 (raw_checked P))
    (proj1 (proj2 (raw_checked P)))) in HB.
  exact HB.
Qed.

Lemma parts_sort_span n (p : Certificate n) : forall G A B R,
  check G p = true -> subject p = Π A B -> supported p R ->
  let '(a,(b,_)) := parts p in @span n R (𝓤 (Nat.max (S a) b)) (type p).
Proof.
  induction p; intros G A B R HP ES HR; cbn [subject] in ES; try discriminate.
  - cbn [parts type]; apply span_reflexive.
  - cbn [check] in HP; repeat rewrite andb_true_iff in HP.
    destruct HP as [[[[[[HP HQ] MP] MQ] EC] ESource] ETarget].
    apply matchesb_correct in MP; destruct MP as [SP TP].
    cbn [supported] in HR; destruct HR as [k [HK [HR [_ HE]]]].
    specialize (IHp1 G A B (R-k) HP ltac:(congruence) HR).
    cbn [parts type]; destruct (parts p1) as [a [b [PA PB]]].
    rewrite TP in IHp1; replace R with ((R-k)+k) by lia.
    eapply span_transitive; eassumption.
Qed.

Lemma actual_product_parts_grade n G A B r (P : @CertificateFor n G (Π A B) (𝓤 r)) R :
  budget P R ->
  let '(existT _ a (existT _ b _)) := product_parts P in r = Nat.max (S a) b.
Proof.
  intro HR; destruct (raw_checked P) as [HP [HS HT]].
  pose proof (parts_sort_span _ (raw P) G A B R HP HS HR) as HC.
  pose proof (extract_parts _ (raw P) G A B (proj1 (raw_checked P))
    (proj1 (proj2 (raw_checked P)))) as E.
  fold (product_parts P) in E.
  destruct (product_parts P) as [a [b [PA PB]]].
  cbn [projT1 projT2 fst snd] in E; rewrite E, HT in HC.
  symmetry; eapply CertificateBoundedUniqueness.CertificateBoundedUniqueness.span_sort_rigid; exact HC.
Qed.

Lemma typing_source_budgets n G t A (d : @typ n G t A) L :
  typing_size d <= L ->
  budget (term_certificate (snd (compile_typing d))) (2*L*L) /\
  budget (classifier_certificate (snd (compile_typing d))) (2*L*L).
Proof.
  intro HD; destruct (proj1 (proj2 compiler_supported) _ _ _ _ d L HD) as [_ [HP HQ]].
  split; eapply budget_mono; [exact HP | nia | exact HQ | nia].
Qed.

Lemma equality_source_budgets n G t u A (d : @equal n G t u A) L :
  equality_size d <= L ->
  budget (left_certificate (snd (compile_equal d))) (2*L*L) /\
  budget (right_certificate (snd (compile_equal d))) (2*L*L) /\
  budget (equality_classifier (snd (compile_equal d))) (2*L*L).
Proof.
  intro HD; destruct (proj2 (proj2 compiler_supported) _ _ _ _ _ d L HD) as [_ [HP [HQ HC]]].
  split; [eapply budget_mono; [exact HP | nia] | split];
    eapply budget_mono; [exact HQ | nia | exact HC | nia].
Qed.

(** In particular this compares the body classifier against the explicit
    formation premise of a source Lambda rule. *)
Theorem typing_formation_coherence n G t A a
  (d : @typ n G t A) (e : typ G A (𝓤 a)) L :
  typing_size d <= L -> typing_size e <= L ->
  @span n (4*L*L) (𝓤 (classifier_rank (snd (compile_typing d)))) (𝓤 a) /\
  classifier_rank (snd (compile_typing d)) = a.
Proof.
  intros HD HE.
  destruct (typing_source_budgets _ _ _ _ d L HD) as [_ HP].
  destruct (typing_source_budgets _ _ _ _ e L HE) as [HQ _].
  assert (HC : @span n (4*L*L) (𝓤 (classifier_rank (snd (compile_typing d)))) (𝓤 a)).
  { replace (4*L*L) with (2*L*L+2*L*L) by nia.
    eapply packet_type_comparison; eassumption. }
  split; [exact HC | eapply CertificateBoundedUniqueness.CertificateBoundedUniqueness.span_sort_rigid; exact HC].
Qed.

Theorem conversion_input_coherence n G t A B a
  (d : @typ n G t A) (e : equal G A B (𝓤 a)) L :
  typing_size d <= L -> equality_size e <= L ->
  @span n (4*L*L) (𝓤 (classifier_rank (snd (compile_typing d)))) (𝓤 a) /\
  classifier_rank (snd (compile_typing d)) = a.
Proof.
  intros HD HE.
  destruct (typing_source_budgets _ _ _ _ d L HD) as [_ HP].
  destruct (equality_source_budgets _ _ _ _ _ e L HE) as [HQ _].
  assert (HC : @span n (4*L*L) (𝓤 (classifier_rank (snd (compile_typing d)))) (𝓤 a)).
  { replace (4*L*L) with (2*L*L+2*L*L) by nia.
    eapply packet_type_comparison; eassumption. }
  split; [exact HC | eapply CertificateBoundedUniqueness.CertificateBoundedUniqueness.span_sort_rigid; exact HC].
Qed.

Theorem equality_conversion_input_coherence n G t u A B a
  (d : @equal n G t u A) (e : equal G A B (𝓤 a)) L :
  equality_size d <= L -> equality_size e <= L ->
  @span n (4*L*L) (𝓤 (equality_rank (snd (compile_equal d)))) (𝓤 a) /\
  equality_rank (snd (compile_equal d)) = a.
Proof.
  intros HD HE.
  destruct (equality_source_budgets _ _ _ _ _ d L HD) as [_ [_ HP]].
  destruct (equality_source_budgets _ _ _ _ _ e L HE) as [HQ _].
  assert (HC : @span n (4*L*L) (𝓤 (equality_rank (snd (compile_equal d)))) (𝓤 a)).
  { replace (4*L*L) with (2*L*L+2*L*L) by nia.
    eapply packet_type_comparison; eassumption. }
  split; [exact HC | eapply CertificateBoundedUniqueness.CertificateBoundedUniqueness.span_sort_rigid; exact HC].
Qed.

Theorem context_grade_coherence n G (H K : @ContextPacket n G) R S :
  context_supported H R -> context_supported K S ->
  forall i, projT1 (H i) = projT1 (K i).
Proof.
  intros HH HK i; eapply packet_sort_agreement;
    [exact (HH i) | exact (HK i)].
Qed.

Theorem application_input_coherence n G f u A B
  (d : @typ n G f (Π A B)) (e : typ G u A) L :
  typing_size d <= L -> typing_size e <= L ->
  let P := snd (compile_typing d) in
  let Q := snd (compile_typing e) in
  let '(existT _ a (existT _ b _)) := product_parts (classifier_certificate P) in
    classifier_rank P = Nat.max (S a) b /\ classifier_rank Q = a.
Proof.
  intros HD HE.
  destruct (typing_source_budgets _ _ _ _ d L HD) as [_ HP].
  destruct (typing_source_budgets _ _ _ _ e L HE) as [_ HQ].
  pose proof (actual_product_parts_grade _ _ _ _ _ (classifier_certificate (snd (compile_typing d))) (2*L*L) HP) as HG.
  pose proof (product_parts_domain_budget _ _ _ _ _ (classifier_certificate (snd (compile_typing d))) (2*L*L) HP) as HA.
  cbn zeta.
  destruct (product_parts (classifier_certificate (snd (compile_typing d)))) as [a [b [PA PB]]].
  split; [exact HG |].
  eapply packet_sort_agreement; [exact HQ | exact HA].
Qed.

End ExplicitCompilerGradeCoherence.
Print Assumptions ExplicitCompilerGradeCoherence.typing_formation_coherence.
Print Assumptions ExplicitCompilerGradeCoherence.conversion_input_coherence.
Print Assumptions ExplicitCompilerGradeCoherence.equality_conversion_input_coherence.
Print Assumptions ExplicitCompilerGradeCoherence.context_grade_coherence.
Print Assumptions ExplicitCompilerGradeCoherence.application_input_coherence.
