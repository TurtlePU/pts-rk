(** Bottom claims are syntactically too large for the exceptional short-input
    range. This uses only the literal decoder and binary alphabet, never
    typing soundness, normalization or external Bottom nontriviality. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes ExplicitRuleCodes
  NativeProofCodes ExplicitProofChecker ExplicitBinaryProofs ProofBinaryCodec PositiveNormalizationSuppliedTower.
Module BottomSuppliedTower.
Import ExplicitRuleCodes.ExplicitRuleCodes ContextLookupCodes.ContextLookupCodes
  NativeProofCodes.NativeProofCodes PositiveNormalizationSuppliedTower.PositiveNormalizationSuppliedTower.
Lemma code_positive c : 1<=code_size c.
Proof. destruct c;cbn [code_size];lia. Qed.
Ltac decoded_judgment H := cbn [decode_judgment] in H;parse_options H;
  inversion H;subst;cbn [encode_judgment];
  repeat match goal with
  | E:decode_nat ?c=Some ?n|-_=>rewrite (nat_decode_encode c n E);clear E
  | E:decode_ctx ?c ?n=Some ?G|-_=>rewrite (ctx_decode_encode c n G E);clear E
  | E:decode_term ?c ?n=Some ?t|-_=>rewrite (term_decode_encode c n t E);clear E end;reflexivity.
Lemma judgment_exact c j : decode_judgment c=Some j->encode_judgment j=c.
Proof.
  intro H;destruct c as [t|h a];[discriminate|];destruct h as [t|x y];[|discriminate].
  destruct t;try discriminate.
  all: destruct a as [s|n x];try discriminate;try solve [decoded_judgment H].
  all: destruct x as [s|G x];try discriminate.
  all: destruct x as [s|t x];try discriminate;try solve [decoded_judgment H].
  destruct x as [s|u A];[discriminate|decoded_judgment H].
Qed.
Theorem bottom_code_size c : ExplicitProofChecker.bottom_claim c=true->19<=code_size c.
Proof.
  unfold ExplicitProofChecker.bottom_claim;destruct (decode_judgment (ExplicitProofChecker.claim c)) as [j|] eqn:E;[|discriminate].
  destruct j as [n G|n G t A|n G t u A];try discriminate;destruct n;[|discriminate].
  intro H;apply term_eqb_correct in H;subst A.
  pose proof (judgment_exact _ _ E) as EQ.
  destruct c as [s|j rest];[discriminate|];cbn [ExplicitProofChecker.claim] in EQ;subst j.
  pose proof (code_positive (encode_ctx G)) as HG.
  pose proof (code_positive (encode_term t)) as HT.
  pose proof (code_positive rest) as HR.
  cbn [encode_judgment code_size Bottom encode_term fin_number].
  change (code_size (encode_nat 0)) with 1.
  lia.
Qed.
Lemma binary_length c : 2*length (ProofBinaryCodec.binary c)=7*code_size c+5.
Proof. induction c;cbn [ProofBinaryCodec.binary code_size length];
  [rewrite ProofBinaryCodec.tag_bits_length|rewrite length_app];lia. Qed.
Theorem bottom_length p c : ProofBinaryCodec.decode p=Some c->
  ExplicitProofChecker.bottom_claim c=true->64<=ProofBinaryCodec.bitlength p.
Proof.
  intros HD HB;pose proof (bottom_code_size c HB) as HS;pose proof (binary_length c) as HL.
  rewrite <-(ProofBinaryCodec.decode_exact p c HD),ProofBinaryCodec.encoded_bitlength;lia.
Qed.
Corollary accepted_bottom_length p : ExplicitBinaryProofs.proof_of_bottom p=true->64<=ProofBinaryCodec.bitlength p.
Proof.
  unfold ExplicitBinaryProofs.proof_of_bottom;destruct (ProofBinaryCodec.decode p) as [c|] eqn:E;[|discriminate].
  unfold ExplicitProofChecker.accepts_bottom;rewrite andb_true_iff;intros [HC HB];eapply bottom_length;eassumption.
Qed.

Definition height L:=cubic_height 2048 (128*64) L.
Lemma height_step n : 3<=n->height (S n)<=2*height n.
Proof. intro H;unfold height,cubic_height;cbn [Nat.pow];nia. Qed.
Lemma height_base : height 64<=2^62.
Proof.
  assert (H:height 64<=2^12*(2^7)^3) by (unfold height,cubic_height;cbn [Nat.pow];nia).
  rewrite <-Nat.pow_mul_r,<-Nat.pow_add_r in H.
  eapply Nat.le_trans;[exact H|apply Nat.pow_le_mono_r;lia].
Qed.
Theorem height_length L : 64<=L->height L<=2^(L-2).
Proof.
  intro H;replace L with (64+(L-64)) by lia;clear H.
  generalize (L-64);clear L;intro k;induction k as [|k IH].
  - change (height 64<=2^62);apply height_base.
  - replace (64+S k) with (S (64+k)) by lia.
    pose proof (height_step (64+k) ltac:(lia)) as HS.
    replace (S (64+k)-2) with (S (64+k-2)) by lia.
    rewrite Nat.pow_succ_r';nia.
Qed.
Theorem height_code p : 64<=ProofBinaryCodec.bitlength p->height (ProofBinaryCodec.bitlength p)<=p/2.
Proof.
  intro HL;assert (HP:p<>0) by (intro E;subst p;change (64<=0) in HL;lia).
  pose proof (ProofBinaryCodec.bitlength_lower p HP) as HB.
  pose proof (height_length _ HL) as HH.
  replace (ProofBinaryCodec.bitlength p-1) with (S (ProofBinaryCodec.bitlength p-2)) in HB by lia.
  rewrite Nat.pow_succ_r' in HB;apply Nat.div_le_lower_bound;lia.
Qed.
Theorem supplied p c B : ProofBinaryCodec.decode p=Some c->ExplicitProofChecker.bottom_claim c=true->
  tower (p/2) 2<=B->tower (height (ProofBinaryCodec.bitlength p)) 2<=B.
Proof. intros HD HC HB;eapply Nat.le_trans;[apply tower_height_monotone,height_code; eapply bottom_length;eassumption|exact HB]. Qed.
End BottomSuppliedTower.
Print Assumptions BottomSuppliedTower.judgment_exact.
Print Assumptions BottomSuppliedTower.bottom_code_size.
Print Assumptions BottomSuppliedTower.bottom_length.
Print Assumptions BottomSuppliedTower.height_length.
Print Assumptions BottomSuppliedTower.height_code.
Print Assumptions BottomSuppliedTower.supplied.
