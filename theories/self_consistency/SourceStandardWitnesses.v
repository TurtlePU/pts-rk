(** Actual standard-program witnesses for original typed source equality.
    The tower height is bounded by the original source's binary length,
    independently of the expanded six-rule compiler and classifier trees. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitJudgments ExplicitRuleCodes
  ExplicitProofChecker ExplicitSourceSize ProofBinaryCodec CertificateEqualityOperations CertificateConversionBounds
  CertificateParallelSpans ExplicitConversionBounds StandardReductionPrograms StandardWitnessEnvelopes.

Module SourceStandardWitnesses.
Import ExplicitRuleCodes.ExplicitRuleCodes ExplicitProofChecker.ExplicitProofChecker ExplicitSourceSize.ExplicitSourceSize
  CertificateEqualityOperations.CertificateEqualityOperations CertificateConversionBounds.CertificateConversionBounds
  CertificateParallelSpans.CertificateParallelSpans ExplicitConversionBounds.ExplicitConversionBounds
  StandardReductionPrograms.StandardReductionPrograms StandardWitnessEnvelopes.StandardWitnessEnvelopes.

Theorem source_standard_witnesses n (G : Ctx nat n) t u A
  (d : ExplicitJudgments.ExplicitJudgments.equal G t u A) L : equality_size d<=L ->
  exists v p q,execute p t=Some v /\ execute q u=Some v /\
    nodes v<=tower L L /\
    steps p+1<=tower (L+30) (L+15) /\ steps q+1<=tower (L+30) (L+15) /\
    code_size (encode p)<=tower (L+30) (L+15) /\ code_size (encode q)<=tower (L+30) (L+15).
Proof.
  intro HL; pose proof (compilation_rounds _ _ _ _ _ d) as HK.
  destruct (endpoint_sizes _ _ _ _ _ d) as [HT HU].
  destruct (witnessed_span _ (compile_equality d) _ _ (compile_equality_witnessed _ _ _ _ _ d)) as [v [PT PU]].
  destruct (parallel_path_tower _ _ _ _ (L+5) PT ltac:(lia) ltac:(lia) ltac:(lia)) as [p [EP [CP MP]]],
    (parallel_path_tower _ _ _ _ (L+5) PU ltac:(lia) ltac:(lia) ltac:(lia)) as [q [EQ [CQ MQ]]].
  assert (HV : nodes v<=tower L L).
  { eapply Nat.le_trans; [apply path_nodes; exact PT|].
    eapply Nat.le_trans with (m:=tower (rounds (compile_equality d)) L);
      [apply tower_monotone; lia|apply tower_height_monotone; lia]. }
  assert (HB : tower (rounds (compile_equality d)+30) (L+5+10)<=tower (L+30) (L+15)).
  { replace (L+5+10) with (L+15) by lia; apply tower_height_monotone; lia. }
  exists v,p,q; repeat split; try assumption; lia.
Qed.

Corollary binary_source_standard_witnesses n (G : Ctx nat n) t u A
  (d : ExplicitJudgments.ExplicitJudgments.equal G t u A) :
  let L:=ProofBinaryCodec.bitlength (ProofBinaryCodec.encode (quote_equality d)) in
  exists v p q,execute p t=Some v /\ execute q u=Some v /\
    nodes v<=tower L L /\
    steps p+1<=tower (L+30) (L+15) /\ steps q+1<=tower (L+30) (L+15) /\
    code_size (encode p)<=tower (L+30) (L+15) /\ code_size (encode q)<=tower (L+30) (L+15).
Proof.
  cbn zeta; apply (source_standard_witnesses n G t u A d).
  pose proof (proj2 (proj2 quoted_size) _ _ _ _ _ d).
  pose proof (ProofBinaryCodec.encoded_size (quote_equality d)); lia.
Qed.

End SourceStandardWitnesses.
Print Assumptions SourceStandardWitnesses.source_standard_witnesses.
Print Assumptions SourceStandardWitnesses.binary_source_standard_witnesses.
