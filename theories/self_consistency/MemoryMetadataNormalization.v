(** Normalize retained metadata while leaving the raw annotated core intact.
    Coverage commutes with this operation, including shared payloads. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax AbstractRewriting.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryBounds PositiveNormalizationMemoryReduction
  MemoryPruning MemoryFieldCoverage MemoryScopeCoverage MemoryNormalCoverage MemoryNormalResults
  NormalizedLeanOperations NormalizedLeanBudgets NormalizedMemoryMetadata NormalizedLeanTransport.
Module MemoryMetadataNormalization.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  MemoryPruning.MemoryPruning MemoryFieldCoverage.MemoryFieldCoverage MemoryScopeCoverage.MemoryScopeCoverage
  MemoryNormalCoverage.MemoryNormalCoverage MemoryNormalResults.MemoryNormalResults
  NormalizedLeanOperations.NormalizedLeanOperations NormalizedLeanBudgets.NormalizedLeanBudgets
  NormalizedMemoryMetadata.NormalizedMemoryMetadata NormalizedLeanTransport.NormalizedLeanTransport.

Fixpoint clean {n} (h:nat) (m:memory n):memory n:=match m with
| MSort r=>MSort r |MVar i=>MVar i
| MPi A B=>MPi (clean h A) (clean h B)
| MLam A b=>MLam (clean h A) (clean h b)
| MApp f u=>MApp (clean h f) (clean h u)
| Keep t g=>Keep (clean h t) (memory_rounds h g) end.

Inductive cleanup : forall {n},memory n->memory n->Prop:=
| clean_sort {n} r : cleanup (@MSort n r) (MSort r)
| clean_var {n} i : cleanup (@MVar n i) (MVar i)
| clean_pi {n} A A' B B' : cleanup A A' ->cleanup B B' ->
    cleanup (@MPi n A B) (MPi A' B')
| clean_lam {n} A A' b b' : cleanup A A' ->cleanup b b' ->
    cleanup (@MLam n A b) (MLam A' b')
| clean_app {n} f f' u u' : cleanup f f' ->cleanup u u' ->
    cleanup (@MApp n f u) (MApp f' u')
| clean_keep {n} t t' g g' : cleanup t t' ->memory_reduces n g g' ->memory_normal g'=true ->
    cleanup (Keep t g) (Keep t' g').

Theorem erasure n (m M:memory n):cleanup m M ->erase M=erase m.
Proof. intro H;induction H;cbn [erase];congruence. Qed.
Theorem reduces n (m M:memory n):cleanup m M ->memory_reduces n m M.
Proof.
  intro H;induction H;try constructor;
    eauto using reduces_pi,reduces_lam,reduces_app,reduces_keep.
Qed.
Theorem unique n (m M N:memory n):cleanup m M ->cleanup m N ->M=N.
Proof.
  intro H;revert N;induction H;intros N HN;dependent elimination HN;try congruence.
  all: f_equal;eauto using MemoryNormalCoverage.MemoryNormalCoverage.normal_unique.
Qed.
Lemma rounds_keep h n (t g:memory n):
  memory_rounds h (Keep t g)=Keep (memory_rounds h t) (memory_rounds h g).
Proof. revert t g;induction h;intros;cbn [memory_rounds memory_pass];auto. Qed.
Lemma rounds_add h k n (m:memory n):
  memory_rounds (h+k) m=memory_rounds k (memory_rounds h m).
Proof. revert m;induction h;intros;cbn [Nat.add memory_rounds];auto. Qed.
Lemma normal_later n (m:memory n) h k: h<=k ->memory_normal (memory_rounds h m)=true ->
  memory_normal (memory_rounds k m)=true.
Proof.
  intros H HK;replace k with (h+(k-h)) by lia;rewrite rounds_add.
  rewrite normal_rounds by exact HK;exact HK.
Qed.

Lemma bounded_passes fuel:forall n (m:memory n) B,Bounded m B ->B<memory_nodes m+fuel ->
  memory_normal (memory_rounds fuel m)=true.
Proof.
  induction fuel as [|fuel IH];intros n m B HB HD.
  - pose proof (bounded_root _ _ _ HB);lia.
  - cbn [memory_rounds].
    destruct (Nat.le_gt_cases (memory_nodes (memory_pass m)) (memory_nodes m)) as [HL|HG].
    + pose proof (pass_nogrowth _ _ HL) as HN;rewrite normal_rounds by exact HN;exact HN.
    + apply (IH _ _ B);[eapply bounded_reduct;[exact HB|apply pass_reduces]|lia].
Qed.
Corollary bounded_normal_rounds n (m:memory n) B:Bounded m B ->
  memory_normal (memory_rounds (S B) m)=true.
Proof. intro H;apply (bounded_passes _ _ _ B H);lia. Qed.

Theorem bounded_cleanup n (m:memory n):forall B,Bounded m B ->cleanup m (clean (S B) m).
Proof.
  induction m;intros K HK;cbn [clean];try solve [constructor].
  - destruct (bounded_pi _ _ _ _ HK);apply clean_pi;auto.
  - destruct (bounded_lam _ _ _ _ HK);apply clean_lam;auto.
  - destruct (bounded_app _ _ _ _ HK);apply clean_app;auto.
  - destruct (bounded_keep _ _ _ _ HK);apply clean_keep;
      auto using memory_rounds_reduces,bounded_normal_rounds.
Qed.
Theorem quiet_cleanup n (m:memory n):metadata_normal m ->cleanup m (clean 1 m).
Proof.
  induction m;intro H;cbn [metadata_normal] in H;cbn [clean];try solve [constructor].
  - apply clean_pi;[apply IHm1|apply IHm2];tauto.
  - apply clean_lam;[apply IHm1|apply IHm2];tauto.
  - apply clean_app;[apply IHm1|apply IHm2];tauto.
  - apply clean_keep;[apply IHm1;tauto|apply memory_rounds_reduces|].
    apply quiet_pass_normal;tauto.
Qed.

Theorem clean_pruned n (m p:memory n):pruning m p ->forall h,pruning (clean h m) (clean h p).
Proof.
  intro H;induction H;intro h;cbn [clean];eauto using pruning,MemoryPruning.MemoryPruning.rounds.
Qed.
Theorem clean_covered n (m p:memory n):covers m p ->forall h,covers (clean h m) (clean h p).
Proof.
  intro H;induction H;intro steps;cbn [clean];try rewrite rounds_keep;
    eauto using covers,clean_pruned,MemoryFieldCoverage.MemoryFieldCoverage.rounds.
Qed.

Theorem eventually_clean n (m M:memory n):cleanup m M ->
  exists k,forall h,k<=h ->clean h m=M.
Proof.
  intro H;induction H.
  - exists 0;intros;reflexivity.
  - exists 0;intros;reflexivity.
  - destruct IHcleanup1 as [k HK],IHcleanup2 as [l HL];exists (Nat.max k l).
    intros h Hh;cbn [clean];rewrite HK,HL by lia;reflexivity.
  - destruct IHcleanup1 as [k HK],IHcleanup2 as [l HL];exists (Nat.max k l).
    intros h Hh;cbn [clean];rewrite HK,HL by lia;reflexivity.
  - destruct IHcleanup1 as [k HK],IHcleanup2 as [l HL];exists (Nat.max k l).
    intros h Hh;cbn [clean];rewrite HK,HL by lia;reflexivity.
  - destruct IHcleanup as [k HK];destruct (normal_passes _ _ _ H0 H1) as [l HL].
    exists (Nat.max k l);intros h Hh;cbn [clean];rewrite HK by lia;f_equal.
    eapply MemoryNormalCoverage.MemoryNormalCoverage.normal_unique;[apply memory_rounds_reduces|eapply normal_later;[|exact HL];lia|exact H0|exact H1].
Qed.
Theorem covered_results n (m p M P:memory n):covers m p ->cleanup m M ->cleanup p P ->covers M P.
Proof.
  intros HC HM HP;destruct (eventually_clean _ _ _ HM) as [k HK].
  destruct (eventually_clean _ _ _ HP) as [l HL].
  pose proof (clean_covered _ _ _ HC (Nat.max k l)) as H.
  rewrite HK,HL in H by lia;exact H.
Qed.

Theorem clean_reduces n (m:memory n):forall h,memory_reduces n m (clean h m).
Proof.
  induction m;intro h;cbn [clean];try constructor;
    eauto using reduces_pi,reduces_lam,reduces_app,reduces_keep,memory_rounds_reduces.
Qed.
Theorem cleanup_after_replacement n (m M:memory n):cleanup m M ->
  forall k (mu:Fin n->memory k) N,cleanup (memory_replace mu m) N ->cleanup (memory_replace mu M) N.
Proof.
  intro H;induction H;intros k mu N HN;cbn [memory_replace] in *;
    try assumption;dependent elimination HN;try (constructor;eauto).
  eapply reaches_normal;[eassumption|eassumption|apply reduction_replaced;exact H0].
Qed.

Theorem clean_erasure n (m:memory n):forall h,erase (clean h m)=erase m.
Proof. induction m;intro h;cbn [clean erase];congruence. Qed.
Theorem idempotent n (m M:memory n):cleanup m M ->cleanup M M.
Proof.
  intro H;induction H;try solve [constructor;assumption].
  apply clean_keep;[exact IHcleanup|constructor|assumption].
Qed.
Theorem normal_identity n (m:memory n):memory_normal m=true ->cleanup m m.
Proof.
  induction m;intro H;cbn [memory_normal] in H;repeat rewrite andb_true_iff in H;
    try solve [constructor];try solve [constructor;[apply IHm1|apply IHm2];tauto].
  apply clean_keep;[apply IHm1;tauto|constructor|tauto].
Qed.
Theorem renamed n (m M:memory n):cleanup m M ->forall k rho,
  cleanup (@memory_rename n k rho m) (memory_rename rho M).
Proof.
  intro H;induction H;intros k rho;cbn [memory_rename];try solve [constructor;auto].
  apply clean_keep;[auto|apply reduction_renamed;assumption|rewrite normal_rename_memory;assumption].
Qed.
Theorem clean_rename n (m:memory n):forall k rho h,
  clean h (@memory_rename n k rho m)=memory_rename rho (clean h m).
Proof. induction m;intros;cbn [memory_rename clean];rewrite ?rounds_rename,?IHm1,?IHm2;reflexivity. Qed.
Lemma lifted_cleanup k n (mu nu:Fin k->memory n):
  (forall i,cleanup (mu i) (nu i)) ->
  forall i,cleanup (memory_transpose mu i) (memory_transpose nu i).
Proof.
  intros H i;dependent elimination i;cbn [memory_transpose fin_match];
    [constructor|apply renamed,H].
Qed.
Theorem cleanup_after_images k (m:memory k):forall n (mu nu:Fin k->memory n) N,
  (forall i,cleanup (mu i) (nu i)) ->
  cleanup (memory_replace mu m) N ->cleanup (memory_replace nu m) N.
Proof.
  induction m;intros dest mu nu N HI HN;cbn [memory_replace] in *.
  - exact HN.
  - dependent elimination HN;apply clean_pi;[eapply IHm1|eapply IHm2];
      eauto using lifted_cleanup.
  - pose proof (unique _ _ _ _ (HI f) HN) as E;rewrite <-E;eapply idempotent;apply HI.
  - dependent elimination HN;apply clean_lam;[eapply IHm1|eapply IHm2];
      eauto using lifted_cleanup.
  - dependent elimination HN;apply clean_app;[eapply IHm1|eapply IHm2];eauto.
  - dependent elimination HN;apply clean_keep;[eapply IHm1;eauto| |assumption].
    eapply reaches_normal;[eassumption|eassumption|apply images_reduced;intro i;apply reduces,HI].
Qed.
Corollary cleanup_after_substitution n (b B:memory (S n)) (u U N:memory n):
  cleanup b B ->cleanup u U ->cleanup (memory_subst b u) N ->cleanup (memory_subst B U) N.
Proof.
  intros HB HU HN;unfold memory_subst in *.
  eapply cleanup_after_images;[|eapply cleanup_after_replacement;eassumption].
  intro i;dependent elimination i;cbn [fin_match];[exact HU|constructor].
Qed.

Theorem quiet_fields n (m:memory n):metadata_normal m ->fields (clean 1 m)=fields m.
Proof.
  induction m;intro H;cbn [metadata_normal] in H;cbn [clean fields erase];
    rewrite ?clean_erasure;try reflexivity.
  - rewrite IHm1,IHm2 by tauto;reflexivity.
  - rewrite IHm1,IHm2 by tauto;reflexivity.
  - rewrite IHm1,IHm2 by tauto;reflexivity.
  - rewrite IHm1 by tauto.
    destruct (quiet_descendant _ _ _ (memory_rounds_reduces _ 1 m2) ltac:(tauto)) as [_ [_ E]].
    rewrite E;reflexivity.
Qed.
Theorem quiet_scopes n (m:memory n):metadata_normal m ->scopes (clean 1 m)=scopes m.
Proof.
  induction m;intro H;cbn [metadata_normal] in H;cbn [clean scopes];try reflexivity.
  - rewrite IHm1,IHm2 by tauto;reflexivity.
  - rewrite IHm1,IHm2 by tauto;reflexivity.
  - rewrite IHm1,IHm2 by tauto;reflexivity.
  - rewrite IHm1 by tauto;cbn [memory_rounds];rewrite quiet_pass_scopes by tauto;reflexivity.
Qed.

Lemma keep_inv n (t g M:memory n):cleanup (Keep t g) M ->
  exists T G,M=Keep T G /\ cleanup t T /\ memory_reduces n g G /\ memory_normal G=true.
Proof. intro H;dependent elimination H;do 2 eexists;repeat split;eauto. Qed.
Lemma pi_inv n (A:memory n) B M:cleanup (MPi A B) M ->
  exists A' B',M=MPi A' B' /\ cleanup A A' /\ cleanup B B'.
Proof. intro H;dependent elimination H;do 2 eexists;repeat split;eauto. Qed.
Lemma lam_inv n (A:memory n) b M:cleanup (MLam A b) M ->
  exists A' b',M=MLam A' b' /\ cleanup A A' /\ cleanup b b'.
Proof. intro H;dependent elimination H;do 2 eexists;repeat split;eauto. Qed.
Lemma app_inv n (f u M:memory n):cleanup (MApp f u) M ->
  exists F U,M=MApp F U /\ cleanup f F /\ cleanup u U.
Proof. intro H;dependent elimination H;do 2 eexists;repeat split;eauto. Qed.
Lemma var_inv n i (M:memory n):cleanup (MVar i) M ->M=MVar i.
Proof. intro H;dependent elimination H;reflexivity. Qed.
Lemma sort_inv n r (M:memory n):cleanup (MSort r) M ->M=MSort r.
Proof. intro H;dependent elimination H;reflexivity. Qed.

Fixpoint ready {n} (m:memory n):Prop:=match m with
| MSort _|MVar _=>True
| MPi A B|MLam A B|MApp A B=>ready A /\ ready B
| Keep t g=>ready t /\ memory_normal g=true end.
Theorem cleanup_ready n (m M:memory n):cleanup m M ->ready M.
Proof. intro H;induction H;cbn [ready];tauto. Qed.
Lemma keep_constant n (t g M:memory n):memory_normal g=true ->cleanup (Keep t g) M ->
  exists T,M=Keep T g /\ cleanup t T.
Proof.
  intros HN HC;destruct (keep_inv _ _ _ _ HC) as [T [G [-> [HT [HG HGN]]]]].
  rewrite <-(normal_reduces_equal _ _ _ HN HG);exists T;auto.
Qed.

End MemoryMetadataNormalization.
Print Assumptions MemoryMetadataNormalization.bounded_cleanup.
Print Assumptions MemoryMetadataNormalization.quiet_cleanup.
Print Assumptions MemoryMetadataNormalization.clean_covered.
Print Assumptions MemoryMetadataNormalization.covered_results.
Print Assumptions MemoryMetadataNormalization.cleanup_after_replacement.
Print Assumptions MemoryMetadataNormalization.cleanup_after_substitution.
Print Assumptions MemoryMetadataNormalization.quiet_fields.
Print Assumptions MemoryMetadataNormalization.quiet_scopes.
