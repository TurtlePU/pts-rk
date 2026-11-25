(** The accepted-input translation contract in ORIGINAL binary length.
    The reconstruction's actual data feeds support collection and compression;
    their exact erasure feeds the existing compiler. Costs compose in the
    constructor/word model. No bit-machine simulation or EA deduction is
    asserted here. Acceptance is the source premise, not a timed recheck. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitJudgments ExplicitRuleCodes
  ExplicitProofChecker ExplicitProofReconstruction ExplicitSourceRoundtrip ExplicitSourceSize
  ExplicitSourceCompression ExplicitCompressedSize ExplicitSourceRanks ExplicitCompilerRanks
  ExplicitCompressedCompiler ExplicitCertificateCompiler ExplicitCompilerMass CertificateMass
  CertificateRankBounds CertificateMassEncoding ExplicitCompilerBudget CertificateWorkEnvelope
  ExplicitCompilerExecution ExplicitCompilerErasure ExplicitCompilerWork
  ExplicitReconstructionExecution ExplicitSupportExecution ExplicitRelabelExecution
  RankCompressionExecution ProofBinaryCodec ProofBinaryExecution SortRenaming RankCompression.

Module ExplicitTranslationExecution.
Import ExplicitJudgments.ExplicitJudgments ExplicitRuleCodes.ExplicitRuleCodes
  ExplicitProofChecker.ExplicitProofChecker ExplicitProofReconstruction.ExplicitProofReconstruction
  ExplicitSourceRoundtrip.ExplicitSourceRoundtrip ExplicitSourceSize.ExplicitSourceSize
  ExplicitSourceCompression.ExplicitSourceCompression ExplicitCompressedSize.ExplicitCompressedSize
  ExplicitReconstructionExecution.ExplicitReconstructionExecution
  ExplicitCompilerBudget.ExplicitCompilerBudget CertificateWorkEnvelope.CertificateWorkEnvelope.

Section Accepted.
Variable c:code.
Variable HC:check c=true.
Variable n:nat.
Variable G:Ctx nat n.
Variables t A:Term nat n.
Variable E:claim c=encode_judgment(TypingJudgment G t A).
Definition source:typ G t A:=recover_claim(claim c)(TypingJudgment G t A)(fst(recover_run c HC))E.
Theorem source_quote:quote_typing source=c.
Proof.
 change(quote_derivation(TypingJudgment G t A)source=c);unfold source;
 rewrite claim_quote;apply recover_run_quote.
Qed.
Theorem source_size:typing_size source<=code_size c.
Proof. rewrite <-source_quote;apply(proj1(proj2 quoted_size)). Qed.
Theorem source_support:length(typing_support source)<=code_size c.
Proof. rewrite <-source_quote;apply(proj1(proj2 support_quoted_bound)). Qed.
Definition support_run:=ExplicitSupportExecution.typing_run source.
Definition erasure_run:=ExplicitRelabelExecution.erase_typing_run source.
Definition relabel_run:=ExplicitRelabelExecution.source_run
  (RankCompressionExecution.rank_run(fst support_run))(fst erasure_run).
Definition compiler_run:=ExplicitCompilerExecution.typing_run(compress_typing source).
Definition output:=ExplicitCompilerExecution.data_term(snd(fst compiler_run)).
Theorem relabel_interface:fst relabel_run=
  ExplicitRelabelExecution.erase_typing(compress_typing source).
Proof.
 unfold relabel_run,support_run,erasure_run.
 rewrite(proj1(proj2 ExplicitSupportExecution.support_value)),
  (proj1(proj2 ExplicitRelabelExecution.erasure_value)).
 apply ExplicitRelabelExecution.compression_value.
Qed.
Theorem compiler_interface:output=ExplicitCertificateCompiler.compile(compress_typing source).
Proof.
 unfold output,compiler_run,ExplicitCertificateCompiler.compile.
 pose proof(proj2(proj1(proj2 ExplicitCompilerErasure.compiler_erasure) _ _ _ _
  (compress_typing source)))as H;rewrite H;reflexivity.
Qed.
Theorem output_checked:
 NativeProofCodes.NativeProofCodes.check(relabel_context(compress(typing_support source))G)output=true/\
 NativeProofCodes.NativeProofCodes.matches output(relabel(compress(typing_support source))t)
   (relabel(compress(typing_support source))A).
Proof. rewrite compiler_interface;apply ExplicitCertificateCompiler.compiled_checked. Qed.

(** The four constructor interfaces above identify the adjacent stages.
    The constant accounts for their tuple/projection glue. *)
Definition translation_work p:=8+snd(ProofBinaryExecution.decode_run p)+snd(recover_run c HC)+
 snd support_run+snd erasure_run+snd relabel_run+snd compiler_run.
Theorem compression_work N:code_size c<=N->
 snd support_run+snd erasure_run+snd relabel_run<=worker_work(S(N+64)).
Proof.
 intro HN;unfold relabel_run,support_run,erasure_run.
 rewrite(proj1(proj2 ExplicitSupportExecution.support_value)),
  (proj1(proj2 ExplicitRelabelExecution.erasure_value)).
 pose proof source_size as HS;pose proof source_support as HL.
 pose proof(proj1(proj2 ExplicitSupportExecution.support_work) _ _ _ _ source N ltac:(lia))as H1.
 pose proof(proj1(proj2 ExplicitRelabelExecution.erasure_work) _ _ _ _ source)as H2.
 pose proof(ExplicitRelabelExecution.compression_work _ _ _ _ source N ltac:(lia)ltac:(lia))as H3.
 eapply Nat.le_trans with(m:=(128*64)*(worker_base(S(N+64)))^4).
 - unfold worker_base;cbn [Nat.pow] in *;nia.
 - apply polynomial_absorb;lia.
Qed.
Theorem translation_tower p:ProofBinaryCodec.decode p=Some c->
 translation_work p<=tower(4*ProofBinaryCodec.bitlength p+10)(ProofBinaryCodec.bitlength p+96).
Proof.
 intro HD;set(L:=ProofBinaryCodec.bitlength p).
 pose proof(proj1(ProofBinaryCodec.decoded_size p c HD))as HN;fold L in HN.
 pose proof(ProofBinaryExecution.decode_tower p)as HDW;fold L in HDW.
 pose proof(reconstruction_tower c HC L ltac:(lia))as HRW.
 pose proof(compression_work L ltac:(lia))as HMW.
 assert(HCW:snd compiler_run<=tower(4*L+4)(L+32)).
 { unfold compiler_run;apply ExplicitCompilerWork.full_work_tower.
   unfold compress_typing;rewrite(proj1(proj2 compressed_size));pose proof source_size;lia. }
 pose proof(ExplicitCompilerWork.worker_seed_tower (L+64) ltac:(lia))as HSmall.
 set(T:=tower(4*L+9)(L+96)).
 assert(Hbase:L+96<=T).
 { unfold T;change(tower 0(L+96)<=tower(4*L+9)(L+96));apply tower_height_monotone;lia. }
 assert(Hdom:forall h b,h<=4*L+9->b<=L+96->tower h b<=T).
 { intros h b Hh Hb;unfold T;eapply Nat.le_trans;
     [apply tower_monotone;exact Hb|apply tower_height_monotone;exact Hh]. }
 assert(HD':snd(ProofBinaryExecution.decode_run p)<=T)by(eapply Nat.le_trans;[exact HDW|apply Hdom;lia]).
 assert(HR':snd(recover_run c HC)<=T)by(eapply Nat.le_trans;[exact HRW|apply Hdom;lia]).
 assert(HM':snd support_run+snd erasure_run+snd relabel_run<=T).
 { eapply Nat.le_trans;[exact HMW|];eapply Nat.le_trans;[eapply Nat.le_trans;[|exact HSmall];lia|apply Hdom;lia]. }
 assert(HC':snd compiler_run<=T)by(eapply Nat.le_trans;[exact HCW|apply Hdom;lia]).
 assert(HT:8+4*T<=2^T).
 { assert(HSq:forall x,4<=x->x*x<=2^x).
   { intros x Hx;induction Hx as[|x Hx IH];[reflexivity|];cbn [Nat.pow];nia. }
   eapply Nat.le_trans;[|apply HSq;lia];nia. }
 unfold translation_work;replace(4*L+10)with(S(4*L+9))by lia;
 change(8+snd(ProofBinaryExecution.decode_run p)+snd(recover_run c HC)+snd support_run+
   snd erasure_run+snd relabel_run+snd compiler_run<=2^T);lia.
Qed.

Theorem binary_data p:ProofBinaryCodec.decode p=Some c->
 CertificateMass.certificate_mass output<=tower(3*ProofBinaryCodec.bitlength p)(ProofBinaryCodec.bitlength p+32)/\
 CertificateRankBounds.certificate_rank output<=S(ProofBinaryCodec.bitlength p)/\
 encodingSize(NativeProofCodes.NativeProofCodes.subject output)<=4*(S(ProofBinaryCodec.bitlength p))^2.
Proof.
 intro HD;set(L:=ProofBinaryCodec.bitlength p).
 pose proof(proj1(ProofBinaryCodec.decoded_size p c HD))as HN;fold L in HN.
 pose proof source_size as HS;pose proof source_support as HL.
 assert(Hrho:forall r,compress(typing_support source)r<=L).
 { intro r;pose proof(compress_bound(typing_support source)r);lia. }
 split.
 - rewrite compiler_interface;apply ExplicitCompilerMass.compiled_data_tower.
   unfold compress_typing;rewrite(proj1(proj2 compressed_size));lia.
 - split.
   + rewrite compiler_interface;apply ExplicitCompilerRanks.compiled_rank_bound.
     unfold compress_typing;apply(proj1(proj2 ExplicitSourceRanks.compressed_literals));exact Hrho.
   + destruct output_checked as[_[HT HA]];rewrite HT.
     pose proof(ExplicitCompressedCompiler.relabel_encoding_nodes _ L Hrho _ t)as HB.
     pose proof(ExplicitCompressedCompiler.typing_fields _ _ _ _ source)as HF.
     pose proof(ExplicitCompressedCompiler.context_scope_mass _ G)as HG;cbn [Nat.pow];nia.
Qed.
End Accepted.
End ExplicitTranslationExecution.
Print Assumptions ExplicitTranslationExecution.source_quote.
Print Assumptions ExplicitTranslationExecution.relabel_interface.
Print Assumptions ExplicitTranslationExecution.output_checked.
Print Assumptions ExplicitTranslationExecution.translation_tower.
Print Assumptions ExplicitTranslationExecution.binary_data.
