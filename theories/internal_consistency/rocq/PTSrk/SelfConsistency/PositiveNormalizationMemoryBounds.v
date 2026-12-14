(** Quantitative iteration of the external memory pass. A normal memory
    result bounds every ORIGINAL beta chain, by confluence, strict counted
    growth and exact erasure lifting. Typed rank descent must still supply
    the number of passes and the normality premise. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
 PositiveNormalizationMemoryReduction PositiveNormalizationMemoryConfluence
 PositiveNormalizationMemoryLifting PositiveNormalizationReductionProfile.

Module PositiveNormalizationMemoryBounds.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
 PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
 PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence
 PositiveNormalizationMemoryLifting.PositiveNormalizationMemoryLifting
 PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile.

Fixpoint memory_rounds {n}(k:nat)(t:memory n):memory n:=
 match k with 0=>t|S k=>memory_rounds k(memory_pass t)end.

Theorem erase_rounds n k(t:memory n):
 erase(memory_rounds k t)=rounds k(erase t).
Proof.
 revert t;induction k;intro t;cbn[memory_rounds rounds];[reflexivity|].
 now rewrite IHk,erase_pass.
Qed.

Theorem memory_rounds_reduces n k(t:memory n):
 memory_reduces n t(memory_rounds k t).
Proof.
 revert t;induction k;intro t;cbn[memory_rounds];[constructor|].
 eapply rtc_trans;[apply pass_reduces|apply IHk].
Qed.

Lemma memory_pass_scaled n(t:memory n):
 2*memory_nodes(memory_pass t)+2<=2^(2*memory_nodes t+2).
Proof.
 pose proof(memory_pass_nodes n t)as H.
 pose proof(Nat.pow_nonzero 2(2*memory_nodes t)ltac:(lia))as HP.
 rewrite Nat.pow_add_r;cbn[Nat.pow];nia.
Qed.

Lemma tower_power k x:tower k(2^x)=2^tower k x.
Proof. induction k;cbn[tower];[reflexivity|now rewrite IHk]. Qed.

Theorem memory_rounds_scaled n k(t:memory n):
 2*memory_nodes(memory_rounds k t)+2<=tower k(2*memory_nodes t+2).
Proof.
 revert t;induction k;intro t;cbn[memory_rounds];[reflexivity|].
 eapply Nat.le_trans;[apply IHk|].
 change(tower k(2*memory_nodes(memory_pass t)+2)<=2^tower k(2*memory_nodes t+2)).
 rewrite <- tower_power;apply tower_monotone,memory_pass_scaled.
Qed.

Corollary memory_rounds_nodes n k(t:memory n):
 memory_nodes(memory_rounds k t)<=tower k(2*memory_nodes t+2).
Proof. pose proof(memory_rounds_scaled n k t);lia. Qed.

Theorem normal_memory_profile n(t v:memory n):
 memory_reduces n t v->memory_normal v=true->
 Profile(erase t)(memory_nodes v)(memory_nodes v).
Proof.
 intros HV HNormal k u HS.
 destruct(original_walk_lifts n k(erase t)u HS t eq_refl)as[N[EN HN]].
 pose proof(walk_nodes n k t N HN)as HK.
 pose proof(normal_form_bounds_reduct n t v N HV HNormal
   (walk_reduces n k t N HN))as HM.
 pose proof(erase_nodes n N)as HE;rewrite EN in HE;split;lia.
Qed.

Theorem normal_rounds_profile n k(t:memory n):
 memory_normal(memory_rounds k t)=true->
 Profile(erase t)(tower k(2*memory_nodes t+2))(tower k(2*memory_nodes t+2)).
Proof.
 intro HN;eapply profile_mono.
 - apply memory_rounds_nodes.
 - apply memory_rounds_nodes.
 - apply normal_memory_profile;[apply memory_rounds_reduces|exact HN].
Qed.

Corollary original_normal_rounds_profile n k(t:Term nat n):
 memory_normal(memory_rounds k(embed t))=true->
 Profile t(tower k(2*nodes t+2))(tower k(2*nodes t+2)).
Proof.
 intro H;pose proof(normal_rounds_profile n k(embed t)H)as HP.
 now rewrite erase_embed,embed_nodes in HP.
Qed.

End PositiveNormalizationMemoryBounds.
Print Assumptions PositiveNormalizationMemoryBounds.memory_rounds_scaled.
Print Assumptions PositiveNormalizationMemoryBounds.normal_memory_profile.
Print Assumptions PositiveNormalizationMemoryBounds.original_normal_rounds_profile.
