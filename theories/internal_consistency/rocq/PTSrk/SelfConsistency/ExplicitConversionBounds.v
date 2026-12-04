(** Original-source bounds for conversion witnesses. In particular the tower
    height is bounded by the source equality derivation's binary length,
    not by the size of the expanded six-rule compiler output. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes ExplicitJudgments
  ExplicitRuleCodes ExplicitProofChecker ExplicitSourceSize ProofBinaryCodec
  CertificateRenaming CertificateSubstitution CertificateEqualityOperations
  CertificateConversionBounds CertificateParallelTraces.

Module ExplicitConversionBounds.
Import NativeProofCodes.NativeProofCodes ExplicitJudgments.ExplicitJudgments
  ExplicitRuleCodes.ExplicitRuleCodes ExplicitProofChecker.ExplicitProofChecker
  ExplicitSourceSize.ExplicitSourceSize
  CertificateRenaming.CertificateRenaming CertificateSubstitution.CertificateSubstitution
  CertificateEqualityOperations.CertificateEqualityOperations
  CertificateConversionBounds.CertificateConversionBounds
  CertificateParallelTraces.CertificateParallelTraces.

Lemma lift_rounds n m F S (e : EqualityCode n) :
  rounds (@lift_equality n m F S e) = rounds e.
Proof. induction e; cbn [lift_equality rounds]; congruence. Qed.

Lemma product_rounds n (e : EqualityCode n) f :
  rounds (eq_product e f) = rounds e + rounds f.
Proof. unfold eq_product; cbn [rounds]; now rewrite !lift_rounds. Qed.
Lemma lambda_rounds n (e : EqualityCode n) f :
  rounds (eq_lambda e f) = rounds e + rounds f.
Proof. unfold eq_lambda; cbn [rounds]; now rewrite !lift_rounds. Qed.
Lemma application_rounds n (e f : EqualityCode n) :
  rounds (eq_application e f) = rounds e + rounds f.
Proof. unfold eq_application; cbn [rounds]; now rewrite !lift_rounds. Qed.

(** Renaming and substitution of a conversion preserve its number of
    parallel rounds, including substitutions which greatly expand its terms.
    Pointwise replacement of equal arguments pays for the traversed subject. *)
Lemma renamed_rounds n (e : EqualityCode n) : forall m f,
  rounds (@rename_equality n e m f) = rounds e.
Proof. induction e; intros; cbn [rename_equality rounds]; congruence. Qed.
Lemma substituted_rounds n (e : EqualityCode n) : forall m f,
  rounds (@replace_equality n e m f) = rounds e.
Proof. induction e; intros; cbn [replace_equality rounds]; congruence. Qed.
Lemma lifted_rounds n m (es : Fin n -> EqualityCode m) K :
  (forall i, rounds (es i) <= K) ->
  forall i, rounds (lift_equalities es i) <= K.
Proof.
  intros H i; dependent elimination i as [fzero | fsucc j].
  - cbn [lift_equalities fin_match rounds]; lia.
  - change (rounds (rename_equality (es j) fsucc) <= K).
    rewrite renamed_rounds; apply H.
Qed.
Theorem equal_replacement_rounds n (t : Term nat n) : forall m es K,
  (forall i, rounds (es i) <= K) ->
  rounds (@equal_replacements n t m es) <= nodes t*K.
Proof.
  induction t; intros m es K HE; cbn [equal_replacements nodes];
    rewrite ?product_rounds, ?lambda_rounds, ?application_rounds; cbn [rounds].
  - lia.
  - specialize (IHt1 _ _ _ HE); specialize (IHt2 _ _ _ (lifted_rounds _ _ _ _ HE)); lia.
  - specialize (HE f); lia.
  - specialize (IHt1 _ _ _ HE); specialize (IHt2 _ _ _ (lifted_rounds _ _ _ _ HE)); lia.
  - specialize (IHt1 _ _ _ HE); specialize (IHt2 _ _ _ HE); lia.
Qed.
Corollary equal_substitution_rounds n (B : Term nat (S n)) e :
  rounds (equal_substitution B e) <= nodes B*rounds e.
Proof.
  unfold equal_substitution; apply equal_replacement_rounds.
  intro i; dependent elimination i; cbn [fin_match rounds]; lia.
Qed.

Theorem compilation_rounds n G t u A (d : @equal n G t u A) :
  rounds (compile_equality d) <= equality_size d.
Proof.
  induction d; cbn [compile_equality equality_size];
    rewrite ?product_rounds, ?lambda_rounds, ?application_rounds;
    cbn [rounds]; unfold local_mass; lia.
Qed.

Lemma endpoint_sizes n G t u A (d : @equal n G t u A) :
  nodes t <= equality_size d /\ nodes u <= equality_size d.
Proof.
  destruct d; cbn [equality_size]; unfold local_mass;
    cbn [judgment_mass conclusion nodes]; split; lia.
Qed.

Theorem source_join_bound n G t u A (d : @equal n G t u A) L :
  equality_size d <= L ->
  exists k v ps qs, k <= L /\ length ps = k /\ length qs = k /\
    run ps t = Some v /\ run qs u = Some v /\
    nodes v <= tower L L /\ trace_weight ps + trace_weight qs <= 6*L*tower L L.
Proof.
  intro HL; pose proof (compilation_rounds _ _ _ _ _ d) as HK.
  destruct (endpoint_sizes _ _ _ _ _ d) as [HT HU].
  destruct (compile_equality_witnessed _ _ _ _ _ d) as [HC [ES ET]].
  destruct (checked_join_traces _ (compile_equality d) HC)
    as [v [ps [qs [PL [QL [PR [QR [PW QW]]]]]]]].
  rewrite ES in PR,PW; rewrite ET in QR,QW.
  assert (TB : forall k x, k <= L -> x <= L -> tower k x <= tower L L).
  { intros k x Hk Hx; eapply Nat.le_trans; [apply tower_monotone,Hx | apply tower_height,Hk]. }
  assert (PT : tower (rounds (compile_equality d)) (nodes t) <= tower L L)
    by (apply TB; lia).
  assert (QT : tower (rounds (compile_equality d)) (nodes u) <= tower L L)
    by (apply TB; lia).
  exists (rounds (compile_equality d)),v,ps,qs.
  split; [lia | split; [exact PL | split; [exact QL |]]].
  split; [exact PR | split; [exact QR | split; [|nia]]].
  pose proof (path_nodes _ _ _ _ (run_sound _ _ _ _ PR)) as HV.
  rewrite PL in HV; lia.
Qed.

Theorem binary_source_join n G t u A (d : @equal n G t u A) :
  let L := ProofBinaryCodec.bitlength (ProofBinaryCodec.encode (quote_equality d)) in
  exists k v ps qs, k <= L /\ length ps = k /\ length qs = k /\
    run ps t = Some v /\ run qs u = Some v /\
    nodes v <= tower L L /\ trace_weight ps + trace_weight qs <= 6*L*tower L L.
Proof.
  cbn zeta; apply (source_join_bound n G t u A d).
  pose proof (proj2 (proj2 quoted_size) _ _ _ _ _ d) as H.
  pose proof (ProofBinaryCodec.encoded_size (quote_equality d)); lia.
Qed.

Theorem source_sort_rigid n G a b A (d : @equal n G (𝓤 a) (𝓤 b) A) : a = b.
Proof.
  destruct (compile_equality_witnessed _ _ _ _ _ d) as [HC [ES ET]].
  eapply checked_sort_rigid; eassumption.
Qed.

Theorem source_product_join n G A A' B B' T
  (d : @equal n G (Π A B) (Π A' B') T) :
  exists C D, path (rounds (compile_equality d)) A C /\
    path (rounds (compile_equality d)) A' C /\
    path (rounds (compile_equality d)) B D /\
    path (rounds (compile_equality d)) B' D /\
    nodes C <= tower (equality_size d) (equality_size d) /\
    nodes D <= tower (equality_size d) (equality_size d).
Proof.
  destruct (compile_equality_witnessed _ _ _ _ _ d) as [HC [ES ET]].
  destruct (checked_product_join _ _ _ _ _ _ HC ES ET)
    as [C [D [HA [HA' [HB [HB' [HN HM]]]]]]].
  pose proof (compilation_rounds _ _ _ _ _ d) as HK.
  destruct (endpoint_sizes _ _ _ _ _ d) as [HS HT]; cbn [nodes] in HS.
  exists C,D; split; [exact HA | split; [exact HA' |]].
  split; [exact HB | split; [exact HB' | split]].
  - eapply Nat.le_trans; [exact HN |].
    eapply Nat.le_trans with (m := tower (rounds (compile_equality d)) (equality_size d));
      [apply tower_monotone; lia | apply tower_height,HK].
  - eapply Nat.le_trans; [exact HM |].
    eapply Nat.le_trans with (m := tower (rounds (compile_equality d)) (equality_size d));
      [apply tower_monotone; lia | apply tower_height,HK].
Qed.

End ExplicitConversionBounds.
Print Assumptions ExplicitConversionBounds.compilation_rounds.
Print Assumptions ExplicitConversionBounds.binary_source_join.
Print Assumptions ExplicitConversionBounds.source_sort_rigid.
Print Assumptions ExplicitConversionBounds.source_product_join.
