From PTSrk Require Import Syntax Context Typing Ranks Reduction AbstractRewriting.
From PTSrk.Combinatory Require Import Core Presentation ProductCatalogue
  IdentityCatalogue ConstantCatalogue SubstitutionCatalogue Hilbert CatalogueHilbert CatalogueEconomy.

(** Nine product + seven identity + fifteen constant + thirty substitution
    shapes. P4/P5 are derived through K/P; K13 was already removed in the
    reference 65-shape presentation; K12/K14 are derived below.
    No native typing theorem is a premise
    of the translation between these independent Hilbert systems. *)
Module CatalogueCompact.

Inductive ProductScheme : Type :=
| P1 (a b : nat) | P2 (a b c : nat) | P3 (a b c : nat)
| P6 (a b : nat) | P7 (a b c : nat) | P8 (a b c : nat)
| P9 (a b c : nat) | P10 (a b c : nat) | P11 (a b c : nat).

Definition embed_product p : ProductCatalogue.Scheme :=
  match p with
  | P1 a b => ProductCatalogue.P1 a b
  | P2 a b c => ProductCatalogue.P2 a b c
  | P3 a b c => ProductCatalogue.P3 a b c
  | P6 a b => ProductCatalogue.P6 a b
  | P7 a b c => ProductCatalogue.P7 a b c
  | P8 a b c => ProductCatalogue.P8 a b c
  | P9 a b c => ProductCatalogue.P9 a b c
  | P10 a b c => ProductCatalogue.P10 a b c
  | P11 a b c => ProductCatalogue.P11 a b c
  end.

Inductive ConstantScheme : Type :=
| K1 (a b : nat)
| K2 (a b : nat)
| K3 (a b : nat)
| K4 (a b : nat)
| K5 (a b : nat)
| K6 (a b : nat)
| K7 (a b c : nat)
| K8 (a b c : nat)
| K9 (a b c : nat)
| K10 (a b c : nat)
| K11 (a b c : nat)
| K15 (a b c : nat)
| K16 (a b c : nat)
| K17 (a b c : nat)
| K18 (a b c : nat).

Definition embed_constant k : CatalogueEconomy.ConstantScheme :=
  match k with
  | K1 a b => CatalogueEconomy.K1 a b
  | K2 a b => CatalogueEconomy.K2 a b
  | K3 a b => CatalogueEconomy.K3 a b
  | K4 a b => CatalogueEconomy.K4 a b
  | K5 a b => CatalogueEconomy.K5 a b
  | K6 a b => CatalogueEconomy.K6 a b
  | K7 a b c => CatalogueEconomy.K7 a b c
  | K8 a b c => CatalogueEconomy.K8 a b c
  | K9 a b c => CatalogueEconomy.K9 a b c
  | K10 a b c => CatalogueEconomy.K10 a b c
  | K11 a b c => CatalogueEconomy.K11 a b c
  | K15 a b c => CatalogueEconomy.K15 a b c
  | K16 a b c => CatalogueEconomy.K16 a b c
  | K17 a b c => CatalogueEconomy.K17 a b c
  | K18 a b c => CatalogueEconomy.K18 a b c
  end.

Inductive Label : Type :=
| Product (p : ProductScheme)
| Identity (p : IdentityCatalogue.Scheme)
| Constant (p : ConstantScheme)
| Substitution (p : SubstitutionCatalogue.Scheme).

Definition embed l : CatalogueEconomy.Label :=
  match l with
  | Product p => CatalogueEconomy.Product (embed_product p)
  | Identity p => CatalogueEconomy.Identity p
  | Constant p => CatalogueEconomy.Constant (embed_constant p)
  | Substitution p => CatalogueEconomy.Substitution p
  end.
Definition subject l := CatalogueEconomy.subject (embed l).
Definition declared_type l := CatalogueEconomy.declared_type (embed l).
Definition type_rank l := CatalogueEconomy.type_rank (embed l).
Definition Derives := Hilbert.Derives subject declared_type.
Definition Code := @Hilbert.Code Label.
Definition expand : Code -> Term nat 0 := Hilbert.expand subject.

(** The four-family independent typing system embeds without consulting
    original PTS typing. This reuses both auxiliary compilation proofs. *)
Lemma core_derivable p A : Presentation.HasType p A ->
  Derives (Presentation.expand p) A.
Proof.
  intro H; induction H; cbn [Presentation.expand].
  - apply Hilbert.derive_universe.
  - exact (Hilbert.derive_scheme subject declared_type (Identity (IdentityCatalogue.I1 a))).
  - exact (Hilbert.derive_scheme subject declared_type (Constant (K1 a b))).
  - exact (Hilbert.derive_scheme subject declared_type
      (Substitution (SubstitutionCatalogue.make SubstitutionCatalogue.S1 a b c 0))).
  - exact (Hilbert.derive_scheme subject declared_type (Product (P1 a b))).
  - eapply Hilbert.derive_apply; eassumption.
  - eapply Hilbert.derive_convert; eassumption.
Qed.

Theorem derive_p4 a c :
  Derives (ProductCatalogue.subject (ProductCatalogue.P4 a c))
    (ProductCatalogue.declared_type (ProductCatalogue.P4 a c)).
Proof.
  eapply Hilbert.derive_subject_reduction.
  - apply core_derivable, ProductCatalogue.p4_code_typed.
  - apply ProductCatalogue.p4_code_beta.
Qed.

Theorem derive_p5 a c :
  Derives (ProductCatalogue.subject (ProductCatalogue.P5 a c))
    (ProductCatalogue.declared_type (ProductCatalogue.P5 a c)).
Proof.
  eapply Hilbert.derive_subject_reduction.
  - apply core_derivable, ProductCatalogue.p5_code_typed.
  - apply ProductCatalogue.p5_code_beta.
Qed.

(** Constant abstraction and product assembly for independently derived
    closed arguments. These lemmas retain lambda annotations exactly. *)
Local Lemma replace_renaming {m n} (rho : Fin m -> Fin n) (t : Term nat m) :
  replace (fun i => var (rho i)) t = rename rho t.
Proof. rewrite <- (replace_rename (fun i => var i) rho t), replace_var; reflexivity. Qed.

Local Ltac normalize_data d :=
  cbn in d; unfold subst, shift in d; cbn in d;
  autorewrite with syntax in d; cbn in d;
  repeat rewrite replace_renaming in d.
Local Ltac head_beta :=
  first [apply step_beta | apply step_app_left; head_beta].
Local Ltac compute_head :=
  eapply rtc_step; [head_beta | cbn; unfold shift, subst; cbn;
    autorewrite with syntax].

Lemma constant_abstraction a b (A B t : Term nat 0) :
  Derives A (𝓤 a) -> Derives B (𝓤 b) -> Derives t A ->
  Derives (lam B (shift t)) (Π B (shift A)).
Proof.
  intros HA HB Ht.
  pose proof (Hilbert.derive_scheme subject declared_type
    (Constant (K1 a b))) as d.
  change (Derives (Core.constant_simple a b) (Core.constant_simple_type a b)) in d.
  pose proof (Hilbert.derive_apply subject declared_type _ _ _ _ d HA) as e.
  normalize_data e.
  pose proof (Hilbert.derive_apply subject declared_type _ _ _ _ e HB) as f.
  normalize_data f.
  pose proof (Hilbert.derive_apply subject declared_type _ _ _ _ f Ht) as g.
  normalize_data g.
  eapply Hilbert.derive_subject_reduction; [exact g |].
  unfold Core.constant_simple. do 3 compute_head. reflexivity.
Qed.

Lemma product_assembly a b (A F : Term nat 0) :
  Derives A (𝓤 a) -> Derives F (Π A (𝓤 b)) ->
  Derives (Core.product a b $ A $ F) (𝓤 (Nat.max (S a) b)).
Proof.
  intros HA HF.
  pose proof (Hilbert.derive_scheme subject declared_type (Product (P1 a b))) as d.
  change (Derives (Core.product a b) (Core.product_type a b)) in d.
  pose proof (Hilbert.derive_apply subject declared_type _ _ _ _ d HA) as e.
  normalize_data e.
  pose proof (Hilbert.derive_apply subject declared_type _ _ _ _ e HF) as f.
  normalize_data f. exact f.
Qed.

Theorem derive_k13 a b c :
  Derives (ConstantCatalogue.subject (ConstantCatalogue.K13 a b c))
    (ConstantCatalogue.declared_type (ConstantCatalogue.K13 a b c)).
Proof.
  change (Derives (lam (𝓤 a) (shift (Π (𝓤 b) (𝓤 c))))
    (Π (𝓤 a) (shift (𝓤 1)))).
  apply (constant_abstraction 0 0); [apply Hilbert.derive_universe |
    apply Hilbert.derive_universe | apply derive_p5].
Qed.

Theorem derive_k14 a b c :
  Derives (ConstantCatalogue.subject (ConstantCatalogue.K14 a b c))
    (ConstantCatalogue.declared_type (ConstantCatalogue.K14 a b c)).
Proof.
  change (Derives (lam (𝓤 a) (shift (lam (𝓤 b) (𝓤 c))))
    (Π (𝓤 a) (shift (Π (𝓤 b) (𝓤 0))))).
  apply (constant_abstraction 1 0); [apply derive_p5 |
    apply Hilbert.derive_universe | apply derive_p4].
Qed.

Theorem derive_k12 a b c :
  Derives (ConstantCatalogue.subject (ConstantCatalogue.K12 a b c))
    (ConstantCatalogue.declared_type (ConstantCatalogue.K12 a b c)).
Proof.
  eapply Hilbert.derive_subject_reduction.
  - apply (product_assembly 0 1 (𝓤 a)
      (ConstantCatalogue.subject (ConstantCatalogue.K13 a b c)));
      [apply Hilbert.derive_universe | apply derive_k13].
  - cbn [ConstantCatalogue.subject]. unfold Core.product. do 2 compute_head.
    eapply rtc_step; [apply step_pi_right, step_beta | reflexivity].
Qed.

Theorem reference_atom_derivable l :
  Derives (CatalogueEconomy.subject l) (CatalogueEconomy.declared_type l).
Proof.
  destruct l as [p|p|p|p].
  - destruct p;
      first [apply derive_p4 | apply derive_p5 |
      exact (Hilbert.derive_scheme subject declared_type (Product (P1 _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Product (P2 _ _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Product (P3 _ _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Product (P6 _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Product (P7 _ _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Product (P8 _ _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Product (P9 _ _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Product (P10 _ _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Product (P11 _ _ _)))].
  - exact (Hilbert.derive_scheme subject declared_type (Identity p)).
  - destruct p; first [apply derive_k12 | apply derive_k14 |
      exact (Hilbert.derive_scheme subject declared_type (Constant (K1 _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Constant (K2 _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Constant (K3 _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Constant (K4 _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Constant (K5 _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Constant (K6 _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Constant (K7 _ _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Constant (K8 _ _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Constant (K9 _ _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Constant (K10 _ _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Constant (K11 _ _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Constant (K15 _ _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Constant (K16 _ _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Constant (K17 _ _ _))) |
      exact (Hilbert.derive_scheme subject declared_type (Constant (K18 _ _ _)))].
  - exact (Hilbert.derive_scheme subject declared_type (Substitution p)).
Qed.

Theorem reference_to_compact M A : CatalogueEconomy.Derives M A -> Derives M A.
Proof. apply CatalogueEconomy.simulate_catalogue, reference_atom_derivable. Qed.

Theorem compact_to_reference M A : Derives M A -> CatalogueEconomy.Derives M A.
Proof.
  apply CatalogueEconomy.simulate_catalogue. intro l.
  exact (Hilbert.derive_scheme CatalogueEconomy.subject CatalogueEconomy.declared_type (embed l)).
Qed.

Theorem derives_iff M A : Derives M A <-> CatalogueEconomy.Derives M A.
Proof. split; [apply compact_to_reference | apply reference_to_compact]. Qed.

Theorem full_derives_iff M A : Derives M A <-> CatalogueHilbert.Derives M A.
Proof. rewrite derives_iff; apply CatalogueEconomy.derives_iff. Qed.

Theorem atom_sound l : @typ nat RankSorts 0 ε (subject l) (declared_type l).
Proof. apply CatalogueEconomy.atom_sound. Qed.

Theorem derives_sound M A : Derives M A -> @typ nat RankSorts 0 ε M A.
Proof. intro H; apply CatalogueEconomy.derives_sound, compact_to_reference, H. Qed.

Theorem derivation_extract M A : Derives M A -> exists c : Code,
  @typ nat RankSorts 0 ε (expand c) A /\ expand c ↠ᵝ M.
Proof. exact (Hilbert.derivation_extract subject declared_type atom_sound M A). Qed.

Theorem derive_declared_type l : Derives (declared_type l) (𝓤 (type_rank l)).
Proof. apply reference_to_compact, CatalogueEconomy.derive_declared_type. Qed.

Print Assumptions core_derivable.
Print Assumptions constant_abstraction.
Print Assumptions product_assembly.
Print Assumptions derive_k12.
Print Assumptions derive_k13.
Print Assumptions derive_k14.
Print Assumptions derive_p4.
Print Assumptions derive_p5.
Print Assumptions reference_atom_derivable.
Print Assumptions reference_to_compact.
Print Assumptions compact_to_reference.
Print Assumptions derives_iff.
Print Assumptions full_derives_iff.
Print Assumptions atom_sound.
Print Assumptions derives_sound.
Print Assumptions derivation_extract.
Print Assumptions derive_declared_type.
End CatalogueCompact.
