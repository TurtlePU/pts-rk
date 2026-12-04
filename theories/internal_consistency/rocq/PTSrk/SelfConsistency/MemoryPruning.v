(** Discarding retained payloads is compatible with the memory operations.
    This relation is for the external proof device; it changes neither the
    original PTS syntax nor any accepted certificate. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryBounds PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence.

Module MemoryPruning.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence.

Derive Signature NoConfusion for memory.

Inductive pruning : forall {n},memory n -> memory n -> Prop :=
| prune_sort {n} a : pruning (@MSort n a) (MSort a)
| prune_var {n} i : pruning (@MVar n i) (MVar i)
| prune_pi {n} A A' B B' : pruning A A' -> pruning B B' ->
    pruning (@MPi n A B) (MPi A' B')
| prune_lam {n} A A' b b' : pruning A A' -> pruning b b' ->
    pruning (@MLam n A b) (MLam A' b')
| prune_app {n} f f' u u' : pruning f f' -> pruning u u' ->
    pruning (@MApp n f u) (MApp f' u')
| prune_keep {n} t t' g g' : pruning t t' -> pruning g g' ->
    pruning (@Keep n t g) (Keep t' g')
| prune_drop {n} t t' g : pruning t t' -> pruning t (@Keep n t' g).

Theorem reflexive n (m : memory n) : pruning m m.
Proof. induction m;constructor;assumption. Qed.

Theorem transitive n (m p q : memory n) : pruning m p -> pruning p q -> pruning m q.
Proof.
  intros Hmp Hpq;revert m Hmp;induction Hpq;intros x HX;
    dependent elimination HX;eauto using pruning.
Qed.

Theorem erasure n (m p : memory n) : pruning m p -> erase m=erase p.
Proof. intro H;induction H;cbn [erase];congruence. Qed.

Theorem nodes n (m p : memory n) : pruning m p -> memory_nodes m<=memory_nodes p.
Proof. intro H;induction H;cbn [memory_nodes];lia. Qed.

Theorem embedded_erasure n (m : memory n) : pruning (embed (erase m)) m.
Proof. induction m;cbn [erase embed];constructor;assumption. Qed.

Theorem renamed n (m p : memory n) : pruning m p ->
  forall k rho,pruning (@memory_rename n k rho m) (memory_rename rho p).
Proof. intro H;induction H;intros;cbn [memory_rename];constructor;auto. Qed.

Lemma lifted_images n k (sigma tau : Fin n -> memory k) :
  (forall i,pruning (sigma i) (tau i)) ->
  forall i,pruning (memory_transpose sigma i) (memory_transpose tau i).
Proof.
  intros H i;dependent elimination i as [fzero|fsucc i];cbn [memory_transpose fin_match].
  - constructor.
  - unfold memory_shift;apply renamed,H.
Qed.

Theorem replaced n (m p : memory n) : pruning m p ->
  forall k (sigma tau : Fin n -> memory k),(forall i,pruning (sigma i) (tau i)) ->
  pruning (memory_replace sigma m) (memory_replace tau p).
Proof.
  intro H;induction H;intros k sigma tau HI;cbn [memory_replace];
    try apply HI;constructor;auto using lifted_images.
Qed.

Theorem substituted n (b c : memory (S n)) (u v : memory n) :
  pruning b c -> pruning u v -> pruning (memory_subst b u) (memory_subst c v).
Proof.
  intros HB HU;apply replaced;[exact HB|].
  intro i;dependent elimination i as [fzero|fsucc i];cbn [fin_match];auto using reflexive.
Qed.

Theorem applied n (f g : memory n) : pruning f g -> forall u v,
  pruning u v -> pruning (memory_apply f u) (memory_apply g v).
Proof.
  intro H;induction H;intros x y HU;cbn [memory_apply];
    repeat first [apply prune_keep|apply prune_drop];
    eauto using pruning,substituted.
Qed.

Theorem passed n (m p : memory n) : pruning m p -> pruning (memory_pass m) (memory_pass p).
Proof.
  intro H;induction H;cbn [memory_pass];eauto using pruning,applied.
Qed.

Theorem rounds n (m p : memory n) k : pruning m p ->
  pruning (memory_rounds k m) (memory_rounds k p).
Proof. revert m p;induction k;intros;cbn [memory_rounds];auto using passed. Qed.

Lemma head_plain n (m p : memory n) : pruning m p ->
  memory_head_plain p=true -> memory_head_plain m=true.
Proof. intro H;induction H;cbn [memory_head_plain];auto;discriminate. Qed.

Theorem normal n (m p : memory n) : pruning m p ->
  memory_normal p=true -> memory_normal m=true.
Proof.
  intro H;induction H;cbn [memory_normal];intros HN;
    repeat rewrite andb_true_iff in *;intuition eauto using head_plain.
Qed.

Theorem descendant_bound n (m p v : memory n) k :
  pruning m p -> memory_normal (memory_rounds k p)=true ->
  memory_reduces n m v -> memory_nodes v<=memory_nodes (memory_rounds k p).
Proof.
  intros HP HN HV;pose proof (rounds _ _ _ k HP) as HK.
  eapply Nat.le_trans;[eapply normal_form_bounds_reduct;
    [apply memory_rounds_reduces|exact (normal _ _ _ HK HN)|exact HV]|].
  exact (nodes _ _ _ HK).
Qed.

End MemoryPruning.
Print Assumptions MemoryPruning.transitive.
Print Assumptions MemoryPruning.erasure.
Print Assumptions MemoryPruning.nodes.
Print Assumptions MemoryPruning.embedded_erasure.
Print Assumptions MemoryPruning.renamed.
Print Assumptions MemoryPruning.replaced.
Print Assumptions MemoryPruning.substituted.
Print Assumptions MemoryPruning.applied.
Print Assumptions MemoryPruning.passed.
Print Assumptions MemoryPruning.rounds.
Print Assumptions MemoryPruning.normal.
Print Assumptions MemoryPruning.descendant_bound.
