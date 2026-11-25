(** Compose the actual compressed source history with the concrete auxiliary
    request interface. Method heads, bounded request counts and independently
    checked request inputs are structural parameters of that interface; no
    auxiliary term or its size is assumed. Native method typing/admission and
    the exact arithmetic proof codec remain separate obligations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
 CertificateSerialization SortRenaming RankCompression
 PositiveNormalizationSerialization PositiveNormalizationSourceExecution
 PositiveNormalizationExecutionTrace PositiveNormalizationExecutionAccounting
 PositiveNormalizationTraceBounds PositiveNormalizationTypedSourceResources
 PositiveNormalizationNativeAuxiliaryAssembly PositiveNormalizationTowerCompatibility
 PositiveNormalizationSuppliedTower.

Module PositiveNormalizationSourceNativeResources.
Import NativeProofCodes.NativeProofCodes
 PositiveNormalizationSerialization.PositiveNormalizationSerialization
 PositiveNormalizationSourceExecution.PositiveNormalizationSourceExecution
 PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
 PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
 PositiveNormalizationTraceBounds.PositiveNormalizationTraceBounds
 PositiveNormalizationTypedSourceResources.PositiveNormalizationTypedSourceResources
 PositiveNormalizationNativeAuxiliaryAssembly.PositiveNormalizationNativeAuxiliaryAssembly
 PositiveNormalizationTowerCompatibility.PositiveNormalizationTowerCompatibility
 PositiveNormalizationSuppliedTower.PositiveNormalizationSuppliedTower.

Local Opaque assembly_constant.

Definition compressed_run(p:Certificate 0):=
 produce_run ε(relabel_certificate(compress(complete_support ε p))p).
Definition source_budget(p:Certificate 0):=
 tower(cubic_height 256 18(code_size(encode_certificate p)))2.
Definition native_source_offset fixed D K:=assembly_constant fixed D K+30.
Definition native_source_budget fixed D K(p:Certificate 0):=
 tower(cubic_height 256(native_source_offset fixed D K)(code_size(encode_certificate p)))2.

Theorem compressed_source_assembly fixed heads requests D K(p:Certificate 0):
 check ε p=true ->
 (forall x,encodingSize(heads x)<=D) ->
 (forall x,Forall(admissible fixed(assembly_input(source_budget p)))(requests x)) ->
 (forall x,length(requests x)<=K) ->
 exists t,assembled heads requests(execution(compressed_run p))t /\
 run_resource encodeN(compressed_run p)<=native_source_budget fixed D K p /\
 code_size(encode_history(execution(compressed_run p)))<=native_source_budget fixed D K p /\
 encodingSize t<=native_source_budget fixed D K p.
Proof.
 intros HC HD HA HK.
 destruct(compressed_typed_source_tower p HC)as[HR HH].
 change(run_resource encodeN(compressed_run p)<=source_budget p)in HR.
 change(code_size(encode_history(execution(compressed_run p)))<=source_budget p)in HH.
 assert(HCalls:history_calls(execution(compressed_run p))<=source_budget p).
 { eapply Nat.le_trans;[apply calls_resource_bound|exact HR]. }
 assert(HPeak:history_peak(execution(compressed_run p))<=source_budget p).
 { eapply Nat.le_trans;[apply history_peak_bound|].
   eapply Nat.le_trans;[apply volume_resource_bound|exact HR]. }
 set(c:=assembly_constant fixed D K).
 set(q:=cubic_height 256 18(code_size(encode_certificate p))).
 assert(HSeed:source_budget p<=tower q(c+2)).
 { unfold source_budget;fold q;apply tower_monotone;lia. }
 destruct(requests_assembled_tower fixed heads requests D K
  (execution(compressed_run p))(source_budget p)q(c+2)
  HD HA HK HCalls HPeak ltac:(unfold c;lia)HSeed)as[t[HT HB]].
 assert(HNative:encodingSize t<=native_source_budget fixed D K p).
 { eapply Nat.le_trans;[exact HB|].
   pose proof(tower_seed_to_two(q+4)(c+2+6))as HE.
   unfold native_source_budget,native_source_offset,cubic_height.
   unfold q,cubic_height in HE;fold c.
   replace(256*(S(code_size(encode_certificate p)))^3+(c+30))
    with(256*(S(code_size(encode_certificate p)))^3+18+4+(c+2+6))by lia.
   exact HE. }
 assert(HBudget:source_budget p<=native_source_budget fixed D K p).
 { unfold source_budget,native_source_budget,native_source_offset,cubic_height.
   apply tower_height_monotone;lia. }
 exists t;exact(conj HT(conj(Nat.le_trans _ _ _ HR HBudget)
  (conj(Nat.le_trans _ _ _ HH HBudget)HNative))).
Qed.

Theorem compressed_source_assembly_supplied fixed heads requests D K(p:Certificate 0)L z B:
 check ε p=true ->
 (forall x,encodingSize(heads x)<=D) ->
 (forall x,Forall(admissible fixed(assembly_input(source_budget p)))(requests x)) ->
 (forall x,length(requests x)<=K) ->
 code_size(encode_certificate p)<=L ->length_threshold 256(native_source_offset fixed D K)<=L ->
 2^(L-1)<=z ->tower(z/2)2<=B ->
 exists t,assembled heads requests(execution(compressed_run p))t /\
 run_resource encodeN(compressed_run p)<=B /\
 code_size(encode_history(execution(compressed_run p)))<=B /\encodingSize t<=B.
Proof.
 intros HC HD HA HK HN HL HZ HB.
 destruct(compressed_source_assembly fixed heads requests D K p HC HD HA HK)as[t[HT[HR[HH HS]]]].
 assert(HBudget:native_source_budget fixed D K p<=B).
 { unfold native_source_budget;eapply supplied_tower_bounds with(a:=256)
    (b:=native_source_offset fixed D K)(N:=code_size(encode_certificate p))(L:=L)(p:=z);
    try eassumption;reflexivity. }
 exists t;exact(conj HT(conj(Nat.le_trans _ _ _ HR HBudget)
  (conj(Nat.le_trans _ _ _ HH HBudget)(Nat.le_trans _ _ _ HS HBudget)))).
Qed.

Theorem compressed_source_assembly_small fixed heads requests D K(p:Certificate 0)L:
 check ε p=true ->
 (forall x,encodingSize(heads x)<=D) ->
 (forall x,Forall(admissible fixed(assembly_input(source_budget p)))(requests x)) ->
 (forall x,length(requests x)<=K) ->
 code_size(encode_certificate p)<=L ->L<length_threshold 256(native_source_offset fixed D K) ->
 let B:=tower(cubic_height 256(native_source_offset fixed D K)
  (length_threshold 256(native_source_offset fixed D K)))2 in
 exists t,assembled heads requests(execution(compressed_run p))t /\
 run_resource encodeN(compressed_run p)<=B /\
 code_size(encode_history(execution(compressed_run p)))<=B /\encodingSize t<=B.
Proof.
 intros HC HD HA HK HN HL;cbn zeta.
 destruct(compressed_source_assembly fixed heads requests D K p HC HD HA HK)as[t[HT[HR[HH HS]]]].
 assert(HBudget:native_source_budget fixed D K p<=tower(cubic_height 256(native_source_offset fixed D K)
  (length_threshold 256(native_source_offset fixed D K)))2).
 { unfold native_source_budget;eapply finite_length_bound with(a:=256)
    (b:=native_source_offset fixed D K)(N:=code_size(encode_certificate p))(L:=L);
    try eassumption;reflexivity. }
 exists t;exact(conj HT(conj(Nat.le_trans _ _ _ HR HBudget)
  (conj(Nat.le_trans _ _ _ HH HBudget)(Nat.le_trans _ _ _ HS HBudget)))).
Qed.

End PositiveNormalizationSourceNativeResources.
Print Assumptions PositiveNormalizationSourceNativeResources.compressed_source_assembly.
Print Assumptions PositiveNormalizationSourceNativeResources.compressed_source_assembly_supplied.
Print Assumptions PositiveNormalizationSourceNativeResources.compressed_source_assembly_small.
