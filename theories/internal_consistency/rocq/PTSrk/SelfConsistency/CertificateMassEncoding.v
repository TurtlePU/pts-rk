(** Encoded size from structural mass, scope and literal rank. All written
    annotations, certificate branches and conversion evidence are charged. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Rank.
From PTSrk.SelfConsistency Require Import NativeProofCodes StructuralCodes
  CertificateSerialization CertificateMass CertificateRankBounds
  PositiveNormalizationSyntaxBounds PositiveNormalizationSourceInput.

Module CertificateMassEncoding.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateRankBounds.CertificateRankBounds
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationSourceInput.PositiveNormalizationSourceInput.

Lemma index_scope n (i : Fin n) : indexSize i <= n.
Proof. induction i;cbn [indexSize];lia. Qed.
Lemma encoding_nodes n (t : Term nat n) : forall R,
  maxRankLiteral t <= R -> encodingSize t <= (R+n+nodes t+1)*nodes t.
Proof.
  induction t;intros R H;cbn [maxRankLiteral encodingSize nodes] in *;
    try match goal with i : Fin _ |- _ => pose proof (index_scope _ i) end;
    try specialize (IHt1 R ltac:(lia));try specialize (IHt2 R ltac:(lia));nia.
Qed.
Lemma encoding_nodes_cap n (t : Term nat n) R K :
  maxRankLiteral t <= R -> n+nodes t <= K ->
  encodingSize t <= (R+K+1)*nodes t.
Proof. intros HR HK;pose proof (encoding_nodes _ t R HR);nia. Qed.
Lemma term_code_cap n (t : Term nat n) R K :
  maxRankLiteral t <= R -> n+nodes t <= K ->
  code_size (encode_term t) <= 3*(R+K+1)*nodes t.
Proof.
  intros HR HK;pose proof (serialized_term_bound _ t);
    pose proof (encoding_nodes_cap _ t R K HR HK);nia.
Qed.

Ltac split_rank_caps := repeat match goal with H : Nat.max _ _ <= _ |- _ =>
  apply Nat.max_lub_iff in H as [? ?] end.
Ltac written_term_bounds R K := repeat match goal with
  | |- context [code_size (encode_term ?t)] =>
    let z:=fresh "z" in let E:=fresh "E" in let H:=fresh "HT" in
    remember (code_size (encode_term t)) as z eqn:E;
    assert (H : z <= 3*(R+K+1)*nodes t) by
      (subst z;apply term_code_cap;lia)
  end.
Ltac written_nat_bounds := repeat match goal with
  | |- context [code_size (encode_nat ?r)] =>
    let z:=fresh "z" in let E:=fresh "E" in let H:=fresh "HN" in
    remember (code_size (encode_nat r)) as z eqn:E;
    pose proof (nat_code_value_bound r) as H;rewrite <- E in H
  end.

Theorem step_code_cap n (p : StepCode n) : forall R K,
  step_rank p <= R -> n+step_mass p <= K ->
  code_size (encode_step p) <= 16*(R+K+1)*step_mass p.
Proof.
  induction p;intros R K HR HK;
    cbn [step_rank step_mass maximum fold_right] in *;split_rank_caps.
  all: try specialize (IHp R K ltac:(lia) ltac:(lia)).
  all: cbn [encode_step code_size];written_term_bounds R K;nia.
Qed.

Theorem equality_code_cap n (p : EqualityCode n) : forall R K,
  equality_rank p <= R -> n+equality_mass p <= K ->
  code_size (encode_equality p) <= 16*(R+K+1)*equality_mass p.
Proof.
  induction p as [t|p|p IHp|p IHp q IHq];intros R K HR HK;
    cbn [equality_rank equality_mass] in *;split_rank_caps.
  all: try specialize (IHp R K ltac:(lia) ltac:(lia)).
  all: try specialize (IHq R K ltac:(lia) ltac:(lia)).
  all: cbn [encode_equality code_size];written_term_bounds R K;try nia.
  pose proof (step_code_cap _ p R K HR ltac:(lia));nia.
Qed.

Theorem certificate_code_cap n (p : Certificate n) : forall R K,
  certificate_rank p <= R -> n+certificate_mass p <= K ->
  code_size (encode_certificate p) <= 16*(R+K+1)*certificate_mass p.
Proof.
  induction p;intros R K HR HK;
    cbn [certificate_rank certificate_mass maximum fold_right] in *;split_rank_caps.
  all: try specialize (IHp1 R K ltac:(lia) ltac:(lia)).
  all: try specialize (IHp2 R K ltac:(lia) ltac:(lia)).
  all: cbn [encode_certificate code_size];written_term_bounds R K;written_nat_bounds.
  all: try match goal with i : Fin _ |- _ =>
    pose proof (index_scope _ i);pose proof (fin_number_indexSize _ i) end.
  all: set (F:=R+K+1) in *;assert (HF : R+K+1=F) by reflexivity;clearbody F.
  all: try nia.
  pose proof (equality_code_cap _ e R K ltac:(assumption) ltac:(lia));nia.
Qed.

Lemma weight_frame F K N a b w :
  1<=F -> N<=K -> 1+a+b<=N ->
  w<=1+17*F*N+32*F*K*a+32*F*K*b -> w<=32*F*K*N.
Proof.
  intros HF HK HN HW.
  pose proof (Nat.mul_le_mono_l _ _ (32*F*K) HN).
  assert (F*N<=F*K) by nia.
  assert (1<=F*K) by nia;nia.
Qed.

Theorem source_weight_cap n (p : Certificate n) : forall R K,
  certificate_rank p <= R -> n+certificate_mass p <= K ->
  source_weight p <= 32*(R+K+1)*K*certificate_mass p.
Proof.
  induction p;intros R K HR HK;
    pose proof (certificate_code_cap _ _ R K HR HK) as HC;
    cbn [certificate_rank certificate_mass maximum fold_right] in HR,HK;split_rank_caps.
  all: try specialize (IHp1 R K ltac:(lia) ltac:(lia)).
  all: try specialize (IHp2 R K ltac:(lia) ltac:(lia)).
  all: cbn [source_weight];fold (@source_weight n) (@source_weight (S n)).
  all: repeat match goal with |- context [encodingSize ?t] =>
    let z:=fresh "z" in let E:=fresh "E" in let H:=fresh "HT" in
    remember (encodingSize t) as z eqn:E;
    assert (H : z <= (R+K+1)*nodes t) by
      (subst z;apply encoding_nodes_cap;lia)
  end.
  all: lazymatch goal with
  | H1 : source_weight ?p <= _, H2 : source_weight ?q <= _ |- _ =>
    eapply weight_frame with (a:=certificate_mass p) (b:=certificate_mass q)
  | _ => eapply weight_frame with (a:=0) (b:=0)
  end.
  all: cbn [certificate_mass] in *;try lia.
  all: set (F:=R+K+1) in *;clearbody F;nia.
Qed.

End CertificateMassEncoding.
Print Assumptions CertificateMassEncoding.certificate_code_cap.
Print Assumptions CertificateMassEncoding.source_weight_cap.
