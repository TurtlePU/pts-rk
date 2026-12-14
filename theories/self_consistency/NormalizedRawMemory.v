(** The raw subject is retained literally; only normal typing metadata is
    cleaned. This representation preserves all lean field and scope maxima. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryBounds
  MemoryPruning MemoryFieldCoverage MemoryScopeCoverage MemoryNormalCoverage MemoryNormalResults
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizationScriptWorkers
  NormalFormAlgebra NormalTypeEnvironments RawTypeSubstitution TypingMemoryCarrier
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedMemoryMetadata
  NormalizedLeanMemory NormalizedLeanOperations NormalizedRawLeanRenaming
  NormalizedLeanBudgets NormalizedLeanTransport MemoryMetadataNormalization.
Module NormalizedRawMemory.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  MemoryPruning.MemoryPruning MemoryFieldCoverage.MemoryFieldCoverage MemoryScopeCoverage.MemoryScopeCoverage
  MemoryNormalCoverage.MemoryNormalCoverage MemoryNormalResults.MemoryNormalResults
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts NormalizationScriptWorkers.NormalizationScriptWorkers
  NormalFormAlgebra.NormalFormAlgebra NormalTypeEnvironments.NormalTypeEnvironments
  RawTypeSubstitution.RawTypeSubstitution TypingMemoryCarrier.TypingMemoryCarrier
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedMemoryMetadata.NormalizedMemoryMetadata NormalizedLeanMemory.NormalizedLeanMemory
  NormalizedLeanOperations.NormalizedLeanOperations NormalizedLeanBudgets.NormalizedLeanBudgets
  NormalizedLeanTransport.NormalizedLeanTransport MemoryMetadataNormalization.MemoryMetadataNormalization.

Lemma metadata_pruned n (m M:memory n):pruning m M ->metadata_normal M ->metadata_normal m.
Proof.
  intro H;induction H;intro HM;cbn [metadata_normal] in *;try tauto.
  split;[apply IHpruning1;tauto|eapply quiet_pruned;[exact H0|tauto]].
Qed.
Theorem lean_metadata n (G:Ctx nat n) t T (P:typ G t T):metadata_normal (lean P).
Proof. eapply metadata_pruned;[apply lean_pruned|apply (proj2 retained_normal)]. Qed.
Definition raw {n G t T} (P:@typ n G t T):memory n:=clean 1 (lean P).
Theorem raw_cleanup n (G:Ctx nat n) t T (P:typ G t T):cleanup (lean P) (raw P).
Proof. apply quiet_cleanup,lean_metadata. Qed.
Theorem raw_ready n (G:Ctx nat n) t T (P:typ G t T):ready (raw P).
Proof. eapply cleanup_ready;apply raw_cleanup. Qed.
Theorem raw_fixed n (G:Ctx nat n) t T (P:typ G t T) M:cleanup (raw P) M ->M=raw P.
Proof.
  intro H;symmetry;eapply MemoryMetadataNormalization.MemoryMetadataNormalization.unique;
    [eapply idempotent;apply raw_cleanup|exact H].
Qed.
Theorem raw_erasure n (G:Ctx nat n) t T (P:typ G t T):erase (raw P)=t.
Proof. unfold raw;rewrite clean_erasure;apply lean_erasure. Qed.
Theorem raw_fields n (G:Ctx nat n) t T (P:typ G t T):fields (raw P)=fields (lean P).
Proof. apply quiet_fields,lean_metadata. Qed.
Theorem raw_scopes n (G:Ctx nat n) t T (P:typ G t T):scopes (raw P)=scopes (lean P).
Proof. apply quiet_scopes,lean_metadata. Qed.
Theorem raw_unique n (G:Ctx nat n) t T U (P:typ G t T) (Q:typ G t U):raw P=raw Q.
Proof. unfold raw;rewrite (lean_unique _ _ _ _ _ P Q);reflexivity. Qed.
Lemma raw_variable n (G:Ctx nat n) i (W:wf G):
  raw (typ_variable G i W)=Keep (MVar i) (embed (G!!i)).
Proof.
  cbn [raw clean lean memory_rounds];rewrite normal_pass;[reflexivity|].
  rewrite embedded_normal;exact (proj1 judgment_normality _ _ W i).
Qed.
Lemma raw_product n (G:Ctx nat n) Ann B A da a b (PAnn:typ G Ann (𝓤 a)) HR (PB:typ (G&A) B (𝓤 b)):
  raw (typ_product G Ann B A da a b PAnn HR PB)=
  Keep (MPi (raw PAnn) (raw PB)) (Keep (MSort (Nat.max (S a) b)) (embed A)).
Proof.
  cbn [raw clean lean memory_rounds memory_pass];rewrite normal_pass;[reflexivity|].
  rewrite embedded_normal;exact (proj1 (proj1 readback_formed _ _ _ _ HR)).
Qed.
Lemma raw_lambda n (G:Ctx nat n) Ann t A B da a b
  (PAnn:typ G Ann (𝓤 a)) HR (PA:typ G A (𝓤 a)) (PB:typ (G&A) B (𝓤 b)) HB (Pt:typ (G&A) t B):
  raw (typ_lambda G Ann t A B da a b PAnn HR PA PB HB Pt)=
  Keep (MLam (raw PAnn) (raw Pt)) (MPi (canonical PA) (canonical PB)).
Proof. reflexivity. Qed.
Lemma raw_application n (G:Ctx nat n) f u A B C du U a b dc
  (Pf:typ G f (Π A B)) (Pu:typ G u A) (PUN:typ G U A) (PA:typ G A (𝓤 a))
  (PB:typ (G&A) B (𝓤 b)) (PC:typ G C (𝓤 b)) HC HR EC:
  raw (typ_application G f u A B C du U a b dc Pf Pu PUN PA PB PC HC HR EC)=
  Keep (Keep (MApp (raw Pf) (raw Pu)) (canonical PUN))
    (Keep (canonical PC) (MPi (canonical PA) (canonical PB))).
Proof. reflexivity. Qed.
Theorem raw_renamed n (G:Ctx nat n) t T (P:typ G t T) k (D:Ctx nat k) rho (WD:wf D):
  CertificateRenaming.CertificateRenaming.lookup_renaming G D rho ->
  forall Q:typ D (rename rho t) (rename rho T),raw Q=memory_rename rho (raw P).
Proof.
  intros HL Q;unfold raw.
  rewrite (NormalizedRawLeanRenaming.NormalizedRawLeanRenaming.renamed_actual _ _ _ _ P _ _ _ WD HL Q).
  apply clean_rename.
Qed.
Corollary raw_weakened n (G:Ctx nat n) t T (P:typ G t T) A a (PA:typ G A (𝓤 a)) HA:
  raw (NormalizedTypeRenaming.NormalizedTypeRenaming.weakened _ _ _ _ P _ _ PA HA)=memory_shift (raw P).
Proof.
  unfold raw;rewrite NormalizedRawLeanRenaming.NormalizedRawLeanRenaming.weakened_actual.
  apply clean_rename.
Qed.

Theorem normal_readback n (m M:memory n) d v:memory_reduces n m M ->memory_normal M=true ->
  readN (erase m) d=Some v ->v=erase M.
Proof.
  intros HR HN ER;destruct (normal_passes _ _ _ HR HN) as [k HK].
  assert (E:memory_rounds k m=M).
  { eapply MemoryNormalCoverage.MemoryNormalCoverage.normal_unique;
      [apply memory_rounds_reduces|exact HK|exact HR|exact HN]. }
  rewrite <-E;exact (memory_readback _ _ _ _ _ HK ER).
Qed.
Lemma normal_keep_parts n (f g M:memory n):memory_reduces n (Keep f g) M ->memory_normal M=true ->
  exists F G,M=Keep F G /\ memory_reduces n f F /\ memory_normal F=true /\
    memory_reduces n g G /\ memory_normal G=true.
Proof.
  intros HR HN;destruct (normal_passes _ _ _ HR HN) as [k HK].
  assert (E:memory_rounds k (Keep f g)=M).
  { eapply MemoryNormalCoverage.MemoryNormalCoverage.normal_unique;
      [apply memory_rounds_reduces|exact HK|exact HR|exact HN]. }
  rewrite MemoryMetadataNormalization.MemoryMetadataNormalization.rounds_keep in E,HK.
  cbn [memory_normal] in HK;apply andb_true_iff in HK.
  do 2 eexists;repeat split;try (symmetry;exact E);try apply memory_rounds_reduces;tauto.
Qed.
Lemma normal_pi_parts n (A:memory n) B M:memory_reduces n (MPi A B) M ->memory_normal M=true ->
  exists A' B',M=MPi A' B' /\ memory_reduces n A A' /\ memory_normal A'=true /\
    memory_reduces (S n) B B' /\ memory_normal B'=true.
Proof.
  intros HR HN;destruct (normal_passes _ _ _ HR HN) as [k HK].
  assert (E:memory_rounds k (MPi A B)=M).
  { eapply MemoryNormalCoverage.MemoryNormalCoverage.normal_unique;
      [apply memory_rounds_reduces|exact HK|exact HR|exact HN]. }
  rewrite rounds_pi in E,HK;cbn [memory_normal] in HK;apply andb_true_iff in HK.
  do 2 eexists;repeat split;try (symmetry;exact E);try apply memory_rounds_reduces;tauto.
Qed.

Theorem input_cleanup r R k n (G:Ctx nat k) (D:Ctx nat n) t T (P:typ G t T)
  sigma tau ds mu nu (WD:wf D):MemoryEnvironment r R G D sigma tau ds mu nu ->
  exists M,cleanup (memory_replace mu (lean P)) M.
Proof.
  intro E;pose proof (raw_input_normal _ _ _ _ _ _ _ _ P _ _ _ _ _ WD E) as HN.
  eexists;apply bounded_cleanup.
  eapply bounded_normal;[apply memory_rounds_reduces|exact HN|reflexivity].
Qed.

Theorem composed_result r R k n (G:Ctx nat k) (D:Ctx nat n) t T N TN
  (P:typ G t T) (PN:typ G N TN) sigma tau ds mu nu dt v V (Q:typ D v V) (WD:wf D) M:
  MemoryEnvironment r R G D sigma tau ds mu nu ->readN t dt=Some N ->
  replace_nf r N tau=Some v ->memory_reduces n (memory_replace mu (lean P)) M ->
  memory_normal M=true ->covers (canonical Q) M.
Proof.
  intros E ER EV HR HNormal.
  pose proof (raw_input_normal _ _ _ _ _ _ _ _ P _ _ _ _ _ WD E) as HN.
  destruct E as [E HE HEN HS HSN HI HC].
  pose proof (composed_coverage _ _ _ _ _ _ _ _ _ P PN _ _ _ _ _ _ _ Q WD ER
    (normalized_environment _ _ _ _ _ _ E) HEN HSN HC HI HN EV) as HQ.
  assert (EM:memory_rounds (S (Nat.max (Nat.max R (NormalizedRedexAllowance.NormalizedRedexAllowance.allowance P)) r))
    (memory_replace mu (lean P))=M).
  { eapply MemoryNormalCoverage.MemoryNormalCoverage.normal_unique;
      [apply memory_rounds_reduces|exact HN|exact HR|exact HNormal]. }
  rewrite EM in HQ;exact HQ.
Qed.

Theorem embedded_result r R k n (G:Ctx nat k) (D:Ctx nat n) sigma tau ds mu nu A A' M:
  MemoryEnvironment r R G D sigma tau ds mu nu ->normalb A=true ->replace_nf r A tau=Some A' ->
  memory_reduces n (memory_replace mu (embed A)) M ->memory_normal M=true ->covers (embed A') M.
Proof.
  intros E HA EA HR HN.
  pose proof (transported_readback r _ _ (quote A) A A sigma tau ds A'
    (proj2 (quote_normal _ _ HA)) (raw_environment_reads _ _ _ _ _ _ (raw_environment _ _ _ _ _ _ _ _ _ E)) EA) as ER.
  assert (EE:erase (memory_replace mu (embed A))=replace sigma A).
  { rewrite erase_replace,erase_embed;apply replace_ext;
    exact (NormalizedLeanBudgets.NormalizedLeanBudgets.raw_erasure _ _ _ _ _ _ _ _ _ E). }
  rewrite <-EE in ER;rewrite (normal_readback _ _ _ _ _ HR HN ER).
  apply cover_pruned,MemoryPruning.MemoryPruning.embedded_erasure.
Qed.

End NormalizedRawMemory.
Print Assumptions NormalizedRawMemory.raw_cleanup.
Print Assumptions NormalizedRawMemory.raw_fields.
Print Assumptions NormalizedRawMemory.raw_scopes.
Print Assumptions NormalizedRawMemory.raw_renamed.
Print Assumptions NormalizedRawMemory.input_cleanup.
Print Assumptions NormalizedRawMemory.composed_result.
Print Assumptions NormalizedRawMemory.embedded_result.
