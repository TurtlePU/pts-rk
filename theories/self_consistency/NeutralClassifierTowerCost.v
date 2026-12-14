(** The input syntax and the original arithmetic codes of the context and
    neutral subject have a fixed elementary bound in the family index. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Rank Bounds Runtime.
From PTSrk.SelfConsistency Require Import NeutralClassifierTower NeutralClassifierTowerSource StructuralCodes ContextLookupCodes ArithmeticTreeCodes ReadbackTreeCodeEnvelope PositiveNormalizationSubstitutionOutput CertificateMass CertificateRankBounds CertificateMassEncoding CertificateQueryEncoding CertificateConversionBounds.
Module NeutralClassifierTowerCost.
Import RankEstimate NeutralClassifierTower.NeutralClassifierTower NeutralClassifierTowerSource.NeutralClassifierTowerSource CertificateMass.CertificateMass CertificateRankBounds.CertificateRankBounds.
Lemma level_size k n:nodes (@level k n)=2^(S k)-1.
Proof. revert n;induction k;intro n;[reflexivity|cbn [level nodes];rewrite !IHk;pose proof (Nat.pow_nonzero 2 (S k) ltac:(lia));rewrite (Nat.pow_succ_r' 2 (S k));lia]. Qed.
Lemma two_size k n:nodes (@two k n)<=8*2^k+8.
Proof. unfold two;cbn [nodes];rewrite !level_size,!Nat.pow_succ_r';lia. Qed.
Lemma lower_size k n (t:Term nat n):nodes (lower k t)<=nodes t+12*2^k+9*k.
Proof.
 revert t;induction k;intro t;[cbn;lia|cbn [lower];eapply Nat.le_trans;[apply IHk|];cbn [nodes];pose proof (two_size k n);rewrite Nat.pow_succ_r';lia].
Qed.
Lemma decl_size k n (w z:Fin n):nodes (classifier k w z)<=5+12*2^k+9*k.
Proof. unfold classifier,family;cbn [nodes];pose proof (lower_size k _ (var (@fzero n):Term nat (S n)));cbn [nodes] in *;lia. Qed.
Definition subject0 k:=subject k (@fzero 3) (fsucc fzero).
Lemma input_size k:context_mass (sigma k)+nodes (subject0 k)<=2^(k+8).
Proof.
 unfold sigma,base,subject0,subject,head_type,argument_type;cbn [context_mass nodes].
 rewrite !level_size;pose proof (two_size k 4);pose proof (decl_size k 2 fzero (fsucc fzero));pose proof (decl_size k 3 (fsucc fzero) (fsucc (fsucc fzero))).
 pose proof (CertificateConversionBounds.le_power_two k);rewrite Nat.pow_add_r,!Nat.pow_succ_r';pose proof (Nat.pow_nonzero 2 k ltac:(lia));change (2^0) with 1 in *;lia.
Qed.
Lemma level_literal k n:maxRankLiteral (@level k n)=0.
Proof. revert n;induction k;intro n;cbn;[reflexivity|rewrite !IHk;reflexivity]. Qed.
Lemma two_literal k n:maxRankLiteral (@two k n)=0.
Proof. unfold two;cbn [maxRankLiteral];rewrite !level_literal;reflexivity. Qed.
Lemma lower_literal k n (t:Term nat n):maxRankLiteral t=0->maxRankLiteral (lower k t)=0.
Proof. revert t;induction k;intros t H;[exact H|apply IHk;cbn [maxRankLiteral];rewrite H,two_literal;reflexivity]. Qed.
Lemma decl_literal k n (w z:Fin n):maxRankLiteral (classifier k w z)=0.
Proof. unfold classifier,family;cbn [maxRankLiteral];rewrite lower_literal by reflexivity;reflexivity. Qed.
Lemma literals k:context_rank (sigma k)=0/\maxRankLiteral (subject0 k)=0.
Proof. unfold sigma,base,head_type,argument_type,subject0,subject;cbn [context_rank maxRankLiteral];rewrite !level_literal,!two_literal,!decl_literal;auto. Qed.
Local Abbreviation encode:=ArithmeticTreeCodes.encode.
Local Abbreviation envelope:=ReadbackTreeCodeEnvelope.envelope.
Definition code_input k:=4+encode (ContextLookupCodes.encode_ctx (sigma k))+encode (StructuralCodes.encode_term (subject0 k)).
Definition code_budget k:=let b:=2^(k+8) in 4+2*envelope (5*(b+5)*(b+5)).
Theorem input_codes k:code_input k<=code_budget k.
Proof.
 pose proof (input_size k) as M;destruct (literals k) as [RC RT];pose (b:=2^(k+8));fold b in M.
 pose proof (CertificateMassEncoding.term_code_cap 4 (subject0 k) 0 (4+b) ltac:(lia) ltac:(lia)) as T.
 pose proof (CertificateQueryEncoding.context_code_cap 4 (sigma k) 0 b ltac:(lia) ltac:(lia)) as C.
 pose proof (ReadbackTreeCodeEnvelope.tree_bound _ (5*(b+5)*(b+5)) ltac:(eapply Nat.le_trans;[exact T|nia])) as tc.
 pose proof (ReadbackTreeCodeEnvelope.tree_bound _ (5*(b+5)*(b+5)) ltac:(eapply Nat.le_trans;[exact C|nia])) as cc.
 unfold code_input,code_budget;fold b;lia.
Qed.
End NeutralClassifierTowerCost.
Print Assumptions NeutralClassifierTowerCost.input_size.
Print Assumptions NeutralClassifierTowerCost.input_codes.
