(** Follow an original annotated reduction position without reducing retained
    metadata. Shared coverage is preserved. Metadata cleanup and arbitrary
    repetition reuse one supplied descendant bound. *)
From Stdlib Require Import Bool.Bool Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax AbstractRewriting.
From PTSrk.SelfConsistency Require Import NativeProofCodes PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction MemoryPruning MemoryFieldCoverage MemoryScopeCoverage
  NormalizedLeanBudgets MemoryMetadataNormalization.
Module MemoryCoreReduction.
Import NativeProofCodes.NativeProofCodes
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  MemoryPruning.MemoryPruning MemoryFieldCoverage.MemoryFieldCoverage
  MemoryScopeCoverage.MemoryScopeCoverage NormalizedLeanBudgets.NormalizedLeanBudgets
  MemoryMetadataNormalization.MemoryMetadataNormalization.

(** False selects the first annotated child; true selects the second. *)
Fixpoint contract_at {n} (p:list bool) (m:memory n) {struct m}:memory n:=match m with
| MSort r=>MSort r |MVar i=>MVar i
| MPi A B=>match p with nil=>MPi A B |cons false q=>MPi (contract_at q A) B |cons true q=>MPi A (contract_at q B) end
| MLam A b=>match p with nil=>MLam A b |cons false q=>MLam (contract_at q A) b |cons true q=>MLam A (contract_at q b) end
| MApp f u=>match p with nil=>memory_apply f u |cons false q=>MApp (contract_at q f) u |cons true q=>MApp f (contract_at q u) end
| Keep t g=>Keep (contract_at p t) g end.
Fixpoint term_at {n} (p:list bool) (t:Term nat n) {struct t}:Term nat n:=match t with
| 𝓤 r=>𝓤 r |var i=>var i
| Π A B=>match p with nil=>Π A B |cons false q=>Π (term_at q A) B |cons true q=>Π A (term_at q B) end
| lam A b=>match p with nil=>lam A b |cons false q=>lam (term_at q A) b |cons true q=>lam A (term_at q b) end
| app f u=>match p with
  | nil=>match f with lam A b=>subst b u | _=>app f u end
  | cons false q=>app (term_at q f) u |cons true q=>app f (term_at q u) end end.
Fixpoint address {n} (s:StepCode n):list bool:=match s with
| Contract _ _ _=>nil
| PiLeft s _|LamLeft s _|AppLeft s _=>cons false (address s)
| PiRight _ s|LamRight _ s|AppRight _ s=>cons true (address s) end.

Theorem erasure n (m:memory n):forall p,erase (contract_at p m)=term_at p (erase m).
Proof.
  induction m;intros [|side path];try destruct side;cbn [contract_at erase term_at];
    try rewrite erase_apply;try rewrite IHm1;try rewrite IHm2;reflexivity.
Qed.
Theorem original_step n (s:StepCode n):term_at (address s) (step_source s)=step_target s.
Proof. induction s;cbn [address term_at step_source step_target];congruence. Qed.
Corollary step_erasure n (s:StepCode n) (m:memory n):erase m=step_source s ->
  erase (contract_at (address s) m)=step_target s.
Proof. intro H;rewrite erasure,H;apply original_step. Qed.

Lemma reduces_refl n (m:memory n):memory_reduces n m m.
Proof. constructor. Qed.
Theorem reduces n (m:memory n):forall p,memory_reduces n m (contract_at p m).
Proof.
  induction m;intros [|side path];try destruct side;cbn [contract_at];
    eauto using reduces_refl,reduces_pi,reduces_lam,reduces_app,reduces_keep,apply_reduces.
Qed.
Theorem pruned n (m M:memory n):pruning m M ->forall p,pruning (contract_at p m) (contract_at p M).
Proof.
  intro H;induction H;intros [|side path];try destruct side;cbn [contract_at];
    eauto using pruning,MemoryPruning.MemoryPruning.applied,MemoryPruning.MemoryPruning.reflexive.
Qed.
Theorem covered n (m M:memory n):covers m M ->forall p,covers (contract_at p m) (contract_at p M).
Proof.
  intro H;induction H;intros [|side path];try destruct side;cbn [contract_at];
    eauto using covers,pruned,MemoryFieldCoverage.MemoryFieldCoverage.applied,
      MemoryFieldCoverage.MemoryFieldCoverage.reflexive.
Qed.

Definition shared {n} (m:memory n) B:Prop:=exists M,Bounded M B /\ covers m M.
Theorem initial n (m:memory n) B:Bounded m B ->shared m B.
Proof. intro H;exists m;split;[exact H|apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive]. Qed.
Theorem covered_shared n (m M:memory n) B:covers m M ->shared M B ->shared m B.
Proof. intros H [v [HB HV]];exists v;split;[exact HB|eapply cover_trans;eassumption]. Qed.
Theorem at_shared n (m:memory n) B p:shared m B ->shared (contract_at p m) B.
Proof.
  intros [M [HB HC]];exists (contract_at p M);split.
  - eapply bounded_reduct;[exact HB|apply reduces].
  - apply covered,HC.
Qed.
Theorem cleaned_shared n (m M:memory n) B:cleanup m M ->shared m B ->shared M B.
Proof.
  intros HM [v [HB HV]];pose proof (bounded_cleanup _ _ _ HB) as HC.
  exists (clean (S B) v);split.
  - eapply bounded_reduct;[exact HB|apply MemoryMetadataNormalization.MemoryMetadataNormalization.reduces,HC].
  - eapply MemoryMetadataNormalization.MemoryMetadataNormalization.covered_results;eassumption.
Qed.
Theorem fields_bounded n (m:memory n) B:shared m B ->fields m<=B.
Proof.
  intros [M [HB HC]];eapply Nat.le_trans;[apply field_bound,HC|].
  eapply Nat.le_trans;[apply fields_nodes|apply bounded_root,HB].
Qed.
Theorem scopes_bounded n (m:memory n) B:shared m B ->scopes m<=n+B.
Proof.
  intros [M [HB HC]];pose proof (covered_scopes _ _ _ HC);pose proof (scope_nodes _ M).
  pose proof (bounded_root _ _ _ HB);lia.
Qed.

Inductive transition {n}:memory n->memory n->Prop:=
| step_at p m M : cleanup (contract_at p m) M ->transition m M
| step_cover m M : covers M m ->transition m M.
Theorem transition_shared n (m M:memory n) B:transition m M ->shared m B ->shared M B.
Proof. intro H;destruct H;intro HB;eauto using cleaned_shared,at_shared,covered_shared. Qed.
Theorem repeated_shared n (m M:memory n) B:RTC transition m M ->shared m B ->shared M B.
Proof. intro H;induction H;intro HB;[exact HB|apply IHRTC;eapply transition_shared;eassumption]. Qed.
Corollary repeated_fields n (m M:memory n) B:Bounded m B ->RTC transition m M ->fields M<=B.
Proof. intros HB HR;apply fields_bounded;eapply repeated_shared;[exact HR|apply initial,HB]. Qed.

End MemoryCoreReduction.
Print Assumptions MemoryCoreReduction.step_erasure.
Print Assumptions MemoryCoreReduction.covered.
Print Assumptions MemoryCoreReduction.at_shared.
Print Assumptions MemoryCoreReduction.cleaned_shared.
Print Assumptions MemoryCoreReduction.repeated_fields.
