(** Retained proof metadata may be shared. The generators below only prune,
    rearrange or duplicate existing Keep payloads; original annotated erasure
    is preserved. The maximum term-field size, rather than expanded proof
    memory size, is monotone under this syntactic coverage relation. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryBounds MemoryPruning.

Module MemoryFieldCoverage.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  MemoryPruning.MemoryPruning.

Fixpoint fields {n} (t : memory n) :=
  match t with
  | MSort _ | MVar _=>1
  | MPi A B | MLam A B=>Nat.max (Bounds.nodes (erase t)) (Nat.max (fields A) (fields B))
  | MApp f u=>Nat.max (Bounds.nodes (erase t)) (Nat.max (fields f) (fields u))
  | Keep t g=>Nat.max (fields t) (fields g)
  end.

Lemma root_field n (t : memory n) : Bounds.nodes (erase t)<=fields t.
Proof. induction t;cbn [erase Bounds.nodes fields];lia. Qed.

Lemma fields_nodes n (t : memory n) : fields t<=memory_nodes t.
Proof.
  induction t;match goal with |- fields ?u<=_=>pose proof (erase_nodes _ u) end;
    cbn [fields memory_nodes] in *;lia.
Qed.

Lemma pruned_fields n (t u : memory n) : pruning t u -> fields t<=fields u.
Proof.
  intro H;induction H;cbn [fields];try lia.
  all: repeat match goal with P : pruning ?x ?y |- _=>
    pose proof (MemoryPruning.MemoryPruning.erasure _ _ _ P);clear P end.
  all: cbn [erase Bounds.nodes];
    repeat match goal with E : erase _=erase _ |- _=>try rewrite E;clear E end;lia.
Qed.

Inductive covers : forall {n},memory n -> memory n -> Prop :=
| cover_pruned {n} t u : pruning t u -> @covers n t u
| cover_trans {n} t u v : covers t u -> covers u v -> @covers n t v
| cover_pi {n} A A' B B' : covers A A' -> covers B B' ->
    @covers n (MPi A B) (MPi A' B')
| cover_lam {n} A A' b b' : covers A A' -> covers b b' ->
    @covers n (MLam A b) (MLam A' b')
| cover_app {n} f f' u u' : covers f f' -> covers u u' ->
    @covers n (MApp f u) (MApp f' u')
| cover_keep {n} t t' g g' : covers t t' -> covers g g' ->
    @covers n (Keep t g) (Keep t' g')
| cover_duplicate {n} t g : @covers n (Keep (Keep t g) g) (Keep t g)
| cover_assoc {n} t g h : @covers n (Keep t (Keep g h)) (Keep (Keep t g) h)
| cover_unassoc {n} t g h : @covers n (Keep (Keep t g) h) (Keep t (Keep g h))
| cover_swap {n} t g h : @covers n (Keep (Keep t g) h) (Keep (Keep t h) g).

Lemma reflexive n (t : memory n) : covers t t.
Proof. apply cover_pruned,MemoryPruning.MemoryPruning.reflexive. Qed.

Lemma duplicate n (t g : memory n) : covers (Keep (Keep t g) g) (Keep t g).
Proof.
  apply cover_duplicate.
Qed.

Theorem erasure n (t u : memory n) : covers t u -> erase t=erase u.
Proof.
  intro H;induction H;cbn [erase];try congruence.
  apply MemoryPruning.MemoryPruning.erasure,H.
Qed.

Theorem field_bound n (t u : memory n) : covers t u -> fields t<=fields u.
Proof.
  intro H;induction H;cbn [fields];try lia;try (apply pruned_fields;assumption).
  all: repeat match goal with P : covers ?x ?y |- _=>pose proof (erasure _ _ _ P);clear P end.
  all: cbn [erase Bounds.nodes];
    repeat match goal with E : erase _=erase _ |- _=>try rewrite E;clear E end;lia.
Qed.

Theorem renamed n (t u : memory n) : covers t u ->
  forall m rho,covers (@memory_rename n m rho t) (memory_rename rho u).
Proof.
  intro H;induction H;intros;cbn [memory_rename];
    eauto using covers,MemoryPruning.MemoryPruning.renamed.
Qed.

Lemma lifted_images n m (sigma tau : Fin n -> memory m) :
  (forall i,covers (sigma i) (tau i)) ->
  forall i,covers (memory_transpose sigma i) (memory_transpose tau i).
Proof.
  intros H i;dependent elimination i;cbn [memory_transpose fin_match];
    [apply reflexive|unfold memory_shift;apply renamed,H].
Qed.

Lemma replaced_same n (t : memory n) : forall m (sigma tau : Fin n -> memory m),
  (forall i,covers (sigma i) (tau i)) ->
  covers (memory_replace sigma t) (memory_replace tau t).
Proof.
  induction t;intros m sigma tau H;cbn [memory_replace];
    eauto using reflexive,cover_pi,cover_lam,cover_app,cover_keep,lifted_images.
Qed.

Theorem replaced n (t u : memory n) : covers t u ->
  forall m (sigma tau : Fin n -> memory m),(forall i,covers (sigma i) (tau i)) ->
  covers (memory_replace sigma t) (memory_replace tau u).
Proof.
  intro H;induction H;intros m sigma tau HE;cbn [memory_replace].
  - eapply cover_trans;[apply replaced_same,HE|].
    apply cover_pruned,MemoryPruning.MemoryPruning.replaced;
      [exact H|intro i;apply MemoryPruning.MemoryPruning.reflexive].
  - eapply cover_trans;[apply IHcovers1,HE|apply IHcovers2;intro i;apply reflexive].
  - apply cover_pi;[apply IHcovers1,HE|apply IHcovers2,lifted_images,HE].
  - apply cover_lam;[apply IHcovers1,HE|apply IHcovers2,lifted_images,HE].
  - apply cover_app;[apply IHcovers1,HE|apply IHcovers2,HE].
  - apply cover_keep;[apply IHcovers1,HE|apply IHcovers2,HE].
  - eapply cover_trans;[apply cover_keep;[apply cover_keep;apply replaced_same,HE|apply replaced_same,HE]|apply cover_duplicate].
  - eapply cover_trans;[apply cover_keep;[apply replaced_same,HE|apply cover_keep;apply replaced_same,HE]|apply cover_assoc].
  - eapply cover_trans;[apply cover_keep;[apply cover_keep;apply replaced_same,HE|apply replaced_same,HE]|apply cover_unassoc].
  - eapply cover_trans;[apply cover_keep;[apply cover_keep;apply replaced_same,HE|apply replaced_same,HE]|apply cover_swap].
Qed.

Lemma substituted n (b c : memory (S n)) (u v : memory n) :
  covers b c -> covers u v -> covers (memory_subst b u) (memory_subst c v).
Proof.
  intros HB HU;apply replaced;[exact HB|].
  intro i;dependent elimination i;cbn [fin_match];auto using reflexive.
Qed.

Lemma applied_images n (f : memory n) : forall u v,
  covers u v -> covers (memory_apply f u) (memory_apply f v).
Proof.
  induction f;intros x y H;cbn [memory_apply];
    repeat apply cover_keep;eauto using cover_app,reflexive,substituted.
Qed.

Theorem applied n (f g : memory n) : covers f g -> forall u v,
  covers u v -> covers (memory_apply f u) (memory_apply g v).
Proof.
  intro H;induction H;intros x y HU;cbn [memory_apply].
  - eapply cover_trans;[apply applied_images,HU|].
    apply cover_pruned,MemoryPruning.MemoryPruning.applied;
      [exact H|apply MemoryPruning.MemoryPruning.reflexive].
  - eapply cover_trans;[apply IHcovers1,HU|apply IHcovers2,reflexive].
  - apply cover_app;[apply cover_pi;assumption|exact HU].
  - repeat apply cover_keep;eauto using reflexive,substituted.
  - apply cover_app;[apply cover_app;assumption|exact HU].
  - apply cover_keep;[apply IHcovers1,HU|exact H0].
  - eapply cover_trans;[apply cover_keep;[apply cover_keep;[apply applied_images,HU|apply reflexive]|apply reflexive]|apply cover_duplicate].
  - eapply cover_trans;[apply cover_keep;[apply applied_images,HU|apply reflexive]|apply cover_assoc].
  - eapply cover_trans;[apply cover_keep;[apply cover_keep;[apply applied_images,HU|apply reflexive]|apply reflexive]|apply cover_unassoc].
  - eapply cover_trans;[apply cover_keep;[apply cover_keep;[apply applied_images,HU|apply reflexive]|apply reflexive]|apply cover_swap].
Qed.

Theorem passed n (t u : memory n) : covers t u -> covers (memory_pass t) (memory_pass u).
Proof.
  intro H;induction H;cbn [memory_pass];eauto using covers,applied,MemoryPruning.MemoryPruning.passed.
Qed.

Theorem rounds n (t u : memory n) k : covers t u ->
  covers (memory_rounds k t) (memory_rounds k u).
Proof. revert t u;induction k;intros;cbn [memory_rounds];auto using passed. Qed.

Corollary rounds_fields n (t u : memory n) k : covers t u ->
  fields (memory_rounds k t)<=memory_nodes (memory_rounds k u).
Proof.
  intro H;eapply Nat.le_trans;[apply field_bound,rounds,H|apply fields_nodes].
Qed.

End MemoryFieldCoverage.
Print Assumptions MemoryFieldCoverage.fields_nodes.
Print Assumptions MemoryFieldCoverage.field_bound.
Print Assumptions MemoryFieldCoverage.erasure.
Print Assumptions MemoryFieldCoverage.renamed.
Print Assumptions MemoryFieldCoverage.replaced.
Print Assumptions MemoryFieldCoverage.applied.
Print Assumptions MemoryFieldCoverage.passed.
Print Assumptions MemoryFieldCoverage.rounds_fields.
