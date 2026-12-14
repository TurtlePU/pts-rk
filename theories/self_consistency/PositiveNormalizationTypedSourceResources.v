(** Independent original-input caps for the typed positive producer. Rank
    compression bounds the literal subject as well as the source certificate;
    raw SortRule labels cannot be charged to their binary length without this
    separately proved step. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime Rank Safety AutomaticBound.
From PTSrk.SelfConsistency Require Import NativeProofCodes StructuralCodes
 CertificateSerialization SerializationBounds SortRenaming RankCompression
 PositiveNormalizationSourceInput PositiveNormalizationSourceCompression
 CertificateAdequacy PositiveNormalizationCertificates PositiveNormalizationSerialization
 PositiveNormalizationSubstitutionBounds PositiveNormalizationSourceCoverage
 PositiveNormalizationSourceExecution PositiveNormalizationSourceOutputResources
 PositiveNormalizationExecutionTrace PositiveNormalizationExecutionAccounting
 PositiveNormalizationMemory PositiveNormalizationMemoryTyping PositiveNormalizationMemorySafety
 PositiveNormalizationMemoryBounds PositiveNormalizationReductionProfile
 PositiveNormalizationCertificateHeight PositiveNormalizationTowerCompatibility
 PositiveNormalizationSuppliedTower.

Module PositiveNormalizationTypedSourceResources.
Import NativeProofCodes.NativeProofCodes
 PositiveNormalizationSourceInput.PositiveNormalizationSourceInput
 PositiveNormalizationSourceCompression.PositiveNormalizationSourceCompression
 PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationSerialization.PositiveNormalizationSerialization
 PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
 PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage
 PositiveNormalizationSourceExecution.PositiveNormalizationSourceExecution
 PositiveNormalizationSourceOutputResources.PositiveNormalizationSourceOutputResources
 PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
 PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
 PositiveNormalizationMemory.PositiveNormalizationMemory
 PositiveNormalizationMemoryTyping.PositiveNormalizationMemoryTyping
 PositiveNormalizationMemorySafety.PositiveNormalizationMemorySafety
 PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
 PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
 PositiveNormalizationCertificateHeight.PositiveNormalizationCertificateHeight
 PositiveNormalizationTowerCompatibility.PositiveNormalizationTowerCompatibility
 PositiveNormalizationSuppliedTower.PositiveNormalizationSuppliedTower.

Lemma subject_code_bound n(p:Certificate n):
 code_size(encode_term(subject p))<=code_size(encode_certificate p).
Proof. destruct p;cbn[subject encode_term encode_certificate code_size];lia. Qed.

Theorem compressed_subject_input_bound(p:Certificate 0):
 encodingSize(subject(relabel_certificate(compress(complete_support ε p))p))<=
 compressed_input_cap p.
Proof.
 rewrite relabel_subject;set(N:=code_size(encode_certificate p)).
 assert(HR:forall x,compress(complete_support ε p)x<=N+2).
 { intro x;pose proof(compressed_label_bound ε p x).
   pose proof(certificate_labels_encoded_size p).
   cbn[context_labels List.length]in H;unfold N;lia. }
 pose proof(relabel_encoding_bound _ (N+2)HR _ (subject p))as HS.
 pose proof(subject_code_bound 0 p)as HC;fold N in HS,HC.
 unfold compressed_input_cap;fold N;cbn[Nat.pow]in *;nia.
Qed.

Theorem typed_memory_normal n d(t:memory n):forall G T,
 @wf nat RankSorts n G ->@typ nat RankSorts n G(erase t)T ->MemorySafe G t d ->
 memory_normal(memory_rounds(S d)t)=true.
Proof.
 revert t;induction d;intros t G T HG HT HS;cbn[memory_rounds].
 - eapply zero_safe_cleanup;eassumption.
 - change(memory_normal(memory_rounds(S d)(memory_pass t))=true).
   eapply IHd;[exact HG|apply pass_erasure_typed;eassumption|eapply memory_pass_safe;eassumption].
Qed.

Theorem typed_original_profile n G(t T:Term nat n)d:
 @wf nat RankSorts n G ->@typ nat RankSorts n G t T ->RankSafe G t d ->
 Profile t(tower(S d)(2*nodes t+2))(tower(S d)(2*nodes t+2)).
Proof.
 intros HG HT HS;apply original_normal_rounds_profile.
 eapply typed_memory_normal;[exact HG|rewrite erase_embed;exact HT|now apply memory_safe_embed].
Qed.

Definition typed_profile_cap s:=tower(2*s+2)(2*s+2).
Definition typed_certificate_cap s:=8^(3*((S(typed_profile_cap s))*(S(typed_profile_cap s))+
 typed_profile_cap s)+2).

Theorem closed_original_profile(t T:Term nat 0)s:
 @typ nat RankSorts 0 ε t T ->encodingSize t<=s ->
 Profile t(typed_profile_cap s)(typed_profile_cap s).
Proof.
 intros HT HS.
 assert(HRank:RankSafe ε t(conservativeRank t)).
 { eapply bound_to_safe;[constructor|exact HT|now apply conservative_rank_sound with(T:=T)]. }
 pose proof(typed_original_profile 0 ε t T(conservativeRank t)(wf_empty)HT HRank)as HP.
 pose proof(conservative_rank_magnitude t)as HD;pose proof(nodes_encoding t)as HN.
 assert(HCap:tower(S(conservativeRank t))(2*nodes t+2)<=typed_profile_cap s).
 { unfold typed_profile_cap;eapply Nat.le_trans with(m:=tower(S(conservativeRank t))(2*s+2));
   [apply tower_monotone;lia|apply tower_height_monotone;lia]. }
 eapply profile_mono;[exact HCap|exact HCap|exact HP].
Qed.

Theorem closed_normal_certificate_bound(t T:Term nat 0)d s:
 @typ nat RankSorts 0 ε t T ->checkN t d=true ->encodingSize t<=s ->
 normal_size d<=typed_certificate_cap s.
Proof.
 intros HT HC HS;unfold typed_certificate_cap.
 eapply accepted_normal_profile_bound;[exact HC|eapply closed_original_profile;eassumption].
Qed.

Theorem closed_typed_source_resources(p:Certificate 0)s:
 check ε p=true ->source_input ε p<=s ->encodingSize(subject p)<=s ->
 run_resource encodeN(produce_run ε p)<=source_output_cap s(typed_certificate_cap s) /\
 code_size(encode_history(execution(produce_run ε p)))<=source_output_cap s(typed_certificate_cap s).
Proof.
 intros HC HI HS;destruct(closed_source_succeeds p HC)as[d[HD HCheck]].
 assert(HDSize:normal_size d<=typed_certificate_cap s).
 { eapply closed_normal_certificate_bound;[apply certificate_sound;exact HC|exact HCheck|exact HS]. }
 eapply source_output_resources;[exact HI|rewrite produce_run_erasure;exact HD|exact HDSize].
Qed.

Theorem compressed_typed_source_resources(p:Certificate 0):check ε p=true ->
 let p':=relabel_certificate(compress(complete_support ε p))p in
 let s:=compressed_input_cap p in
 run_resource encodeN(produce_run ε p')<=source_output_cap s(typed_certificate_cap s) /\
 code_size(encode_history(execution(produce_run ε p')))<=source_output_cap s(typed_certificate_cap s).
Proof.
 intro HC;cbn zeta;apply closed_typed_source_resources.
 - exact(compressed_certificate_checked ε p HC).
 - apply compressed_source_input_bound.
 - apply compressed_subject_input_bound.
Qed.

Theorem typed_source_cap_tower s:
 source_output_cap s(typed_certificate_cap s)<=tower(4*s+18)2.
Proof.
 eapply Nat.le_trans with(m:=tower(2*s+10)(2*s+8)).
 - replace(2*s+10)with((2*s+2)+8)by lia.
   replace(2*s+8)with((2*s+2)+6)by lia.
   eapply source_output_profile_tower with(H:=typed_profile_cap s)(M:=typed_profile_cap s);
     [lia|reflexivity|reflexivity|reflexivity].
 - pose proof(tower_seed_to_two(2*s+10)(2*s+8))as H.
   replace(2*s+10+(2*s+8))with(4*s+18)in H by lia;exact H.
Qed.

Theorem compressed_typed_source_tower(p:Certificate 0):check ε p=true ->
 let p':=relabel_certificate(compress(complete_support ε p))p in
 let N:=code_size(encode_certificate p)in
 run_resource encodeN(produce_run ε p')<=tower(256*(S N)^3+18)2 /\
 code_size(encode_history(execution(produce_run ε p')))<=tower(256*(S N)^3+18)2.
Proof.
 intro HC;cbn zeta;destruct(compressed_typed_source_resources p HC)as[HR HH].
 pose proof(typed_source_cap_tower(compressed_input_cap p))as HB.
 unfold compressed_input_cap in HB.
 replace(4*(64*(S(code_size(encode_certificate p)))^3)+18)
 with(256*(S(code_size(encode_certificate p)))^3+18)in HB by lia.
 split;eapply Nat.le_trans;[exact HR|exact HB|exact HH|exact HB].
Qed.

(** The exact proof-number codec must separately justify the displayed
    finite-alphabet/binary-length relation. This is the numerical interface,
    with both the eventual threshold and the finite exceptions explicit. *)
Theorem compressed_source_supplied_tower(p:Certificate 0)L z B:
 check ε p=true ->code_size(encode_certificate p)<=L ->8280<=L ->
 2^(L-1)<=z ->tower(z/2)2<=B ->
 let p':=relabel_certificate(compress(complete_support ε p))p in
 run_resource encodeN(produce_run ε p')<=B /\
 code_size(encode_history(execution(produce_run ε p')))<=B.
Proof.
 intros HC HN HL HZ HB;cbn zeta;destruct(compressed_typed_source_tower p HC)as[HR HH].
 split;eapply supplied_tower_bounds with(a:=256)(b:=18)(L:=L)(p:=z);
 try eassumption;change(8280<=L);exact HL.
Qed.

Theorem compressed_source_small_length(p:Certificate 0)L:
 check ε p=true ->code_size(encode_certificate p)<=L ->L<8280 ->
 let p':=relabel_certificate(compress(complete_support ε p))p in
 let B:=tower(cubic_height 256 18 8280)2 in
 run_resource encodeN(produce_run ε p')<=B /\
 code_size(encode_history(execution(produce_run ε p')))<=B.
Proof.
 intros HC HN HL;cbn zeta;destruct(compressed_typed_source_tower p HC)as[HR HH].
 split;eapply finite_length_bound with(a:=256)(b:=18)(L:=L);
 try eassumption;change(L<8280);exact HL.
Qed.

End PositiveNormalizationTypedSourceResources.
Print Assumptions PositiveNormalizationTypedSourceResources.compressed_subject_input_bound.

Print Assumptions PositiveNormalizationTypedSourceResources.typed_memory_normal.
Print Assumptions PositiveNormalizationTypedSourceResources.closed_original_profile.
Print Assumptions PositiveNormalizationTypedSourceResources.closed_normal_certificate_bound.
Print Assumptions PositiveNormalizationTypedSourceResources.compressed_typed_source_resources.

Print Assumptions PositiveNormalizationTypedSourceResources.typed_source_cap_tower.
Print Assumptions PositiveNormalizationTypedSourceResources.compressed_typed_source_tower.

Print Assumptions PositiveNormalizationTypedSourceResources.compressed_source_supplied_tower.
Print Assumptions PositiveNormalizationTypedSourceResources.compressed_source_small_length.
