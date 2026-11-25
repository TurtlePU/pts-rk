From Stdlib Require Import Arith.PeanoNat.
From PTSrk Require Import Syntax.
From PTSrk.Combinatory Require Import Core ProductCatalogue IdentityCatalogue
  ConstantCatalogue SubstitutionCatalogue CatalogueHilbert.

(** Literal closure under INDEPENDENT relabeling of universe occurrences.
    This is stronger than replacing one repeated sort occurrence.  It does
    not erase binder annotations, identify distinct variables, or assume an
    original typing judgment.  It is syntactic support for Definition 7.3(I),
    not the Bunder--Dekkers deduction/completeness theorem. *)
Module CatalogueFreshening.

Fixpoint occurrences {n} (t : Term nat n) : nat :=
  match t with
  | 𝓤 _ => 1
  | var _ => 0
  | Π A B | lam A B => occurrences A + occurrences B
  | app f x => occurrences f + occurrences x
  end.

Fixpoint relabel_from {n} (ρ : nat -> nat) (k : nat)
  (t : Term nat n) : Term nat n :=
  match t with
  | 𝓤 _ => 𝓤 (ρ k)
  | var i => var i
  | Π A B => Π (relabel_from ρ k A)
      (relabel_from ρ (k + occurrences A) B)
  | lam A B => lam (relabel_from ρ k A)
      (relabel_from ρ (k + occurrences A) B)
  | app f x => app (relabel_from ρ k f)
      (relabel_from ρ (k + occurrences f) x)
  end.

Definition relabel {n} (ρ : nat -> nat) (t : Term nat n) :=
  relabel_from ρ 0 t.

Definition product (ρ : nat -> nat) (s : ProductCatalogue.Scheme) :=
  match s with
  | ProductCatalogue.P1 _ _ => ProductCatalogue.P1 (ρ 0) (ρ 1)
  | ProductCatalogue.P2 _ _ _ => ProductCatalogue.P2 (ρ 0) (ρ 1) (ρ 2)
  | ProductCatalogue.P3 _ _ _ => ProductCatalogue.P3 (ρ 0) (ρ 1) (ρ 2)
  | ProductCatalogue.P4 _ _ => ProductCatalogue.P4 (ρ 0) (ρ 1)
  | ProductCatalogue.P5 _ _ => ProductCatalogue.P5 (ρ 0) (ρ 1)
  | ProductCatalogue.P6 _ _ => ProductCatalogue.P6 (ρ 0) (ρ 1)
  | ProductCatalogue.P7 _ _ _ => ProductCatalogue.P7 (ρ 0) (ρ 1) (ρ 2)
  | ProductCatalogue.P8 _ _ _ => ProductCatalogue.P8 (ρ 0) (ρ 1) (ρ 2)
  | ProductCatalogue.P9 _ _ _ => ProductCatalogue.P9 (ρ 0) (ρ 1) (ρ 2)
  | ProductCatalogue.P10 _ _ _ => ProductCatalogue.P10 (ρ 0) (ρ 1) (ρ 2)
  | ProductCatalogue.P11 _ _ _ => ProductCatalogue.P11 (ρ 0) (ρ 1) (ρ 2)
  end.

Definition identity (ρ : nat -> nat) (s : IdentityCatalogue.Scheme) :=
  match s with
  | IdentityCatalogue.I1 _ => IdentityCatalogue.I1 (ρ 0)
  | IdentityCatalogue.I2 _ => IdentityCatalogue.I2 (ρ 0)
  | IdentityCatalogue.I3 _ => IdentityCatalogue.I3 (ρ 0)
  | IdentityCatalogue.I4 _ => IdentityCatalogue.I4 (ρ 0)
  | IdentityCatalogue.I5 _ _ => IdentityCatalogue.I5 (ρ 0) (ρ 1)
  | IdentityCatalogue.I6 _ _ => IdentityCatalogue.I6 (ρ 0) (ρ 1)
  | IdentityCatalogue.I7 _ _ => IdentityCatalogue.I7 (ρ 0) (ρ 1)
  end.

Definition constant (ρ : nat -> nat) (s : ConstantCatalogue.Scheme) :=
  match s with
  | ConstantCatalogue.K1 _ _ => ConstantCatalogue.K1 (ρ 0) (ρ 1)
  | ConstantCatalogue.K2 _ _ => ConstantCatalogue.K2 (ρ 0) (ρ 1)
  | ConstantCatalogue.K3 _ _ => ConstantCatalogue.K3 (ρ 0) (ρ 1)
  | ConstantCatalogue.K4 _ _ => ConstantCatalogue.K4 (ρ 0) (ρ 1)
  | ConstantCatalogue.K5 _ _ => ConstantCatalogue.K5 (ρ 0) (ρ 1)
  | ConstantCatalogue.K6 _ _ => ConstantCatalogue.K6 (ρ 0) (ρ 1)
  | ConstantCatalogue.K7 _ _ _ => ConstantCatalogue.K7 (ρ 0) (ρ 1) (ρ 2)
  | ConstantCatalogue.K8 _ _ _ => ConstantCatalogue.K8 (ρ 0) (ρ 1) (ρ 2)
  | ConstantCatalogue.K9 _ _ _ => ConstantCatalogue.K9 (ρ 0) (ρ 1) (ρ 2)
  | ConstantCatalogue.K10 _ _ _ => ConstantCatalogue.K10 (ρ 0) (ρ 1) (ρ 2)
  | ConstantCatalogue.K11 _ _ _ => ConstantCatalogue.K11 (ρ 0) (ρ 1) (ρ 2)
  | ConstantCatalogue.K12 _ _ _ => ConstantCatalogue.K12 (ρ 0) (ρ 1) (ρ 2)
  | ConstantCatalogue.K13 _ _ _ => ConstantCatalogue.K13 (ρ 0) (ρ 1) (ρ 2)
  | ConstantCatalogue.K14 _ _ _ => ConstantCatalogue.K14 (ρ 0) (ρ 1) (ρ 2)
  | ConstantCatalogue.K15 _ _ _ => ConstantCatalogue.K15 (ρ 0) (ρ 1) (ρ 2)
  | ConstantCatalogue.K16 _ _ _ => ConstantCatalogue.K16 (ρ 0) (ρ 1) (ρ 2)
  | ConstantCatalogue.K17 _ _ _ => ConstantCatalogue.K17 (ρ 0) (ρ 1) (ρ 2)
  | ConstantCatalogue.K18 _ _ _ => ConstantCatalogue.K18 (ρ 0) (ρ 1) (ρ 2)
  end.

Definition substitution (ρ : nat -> nat) (s : SubstitutionCatalogue.Scheme) :=
  SubstitutionCatalogue.make (SubstitutionCatalogue.shape s)
    (ρ 0) (ρ 1) (ρ 2) (ρ 3).

Definition label (ρ : nat -> nat) (l : CatalogueHilbert.Label) :=
  match l with
  | CatalogueHilbert.Product s => CatalogueHilbert.Product (product ρ s)
  | CatalogueHilbert.Identity s => CatalogueHilbert.Identity (identity ρ s)
  | CatalogueHilbert.Constant s => CatalogueHilbert.Constant (constant ρ s)
  | CatalogueHilbert.Substitution s => CatalogueHilbert.Substitution (substitution ρ s)
  end.

Theorem subject_exact ρ l :
  relabel ρ (CatalogueHilbert.subject l) =
  CatalogueHilbert.subject (label ρ l).
Proof.
  destruct l as [s|s|s|[p a b c d]]; [destruct s|destruct s|destruct s|destruct p];
    reflexivity.
Qed.

Definition type_code (ρ : nat -> nat) (l : CatalogueHilbert.Label) :
  CatalogueHilbert.TypeCode :=
  match CatalogueHilbert.type_code l with
  | CatalogueHilbert.SortCode _ => CatalogueHilbert.SortCode (ρ 0)
  | CatalogueHilbert.SchemeCode k => CatalogueHilbert.SchemeCode (label ρ k)
  end.

Theorem type_exact ρ l :
  relabel ρ (CatalogueHilbert.declared_type l) =
  CatalogueHilbert.expand_type_code (type_code ρ l).
Proof.
  rewrite <- CatalogueHilbert.type_code_exact.
  unfold type_code.
  destruct (CatalogueHilbert.type_code l); cbn [CatalogueHilbert.expand_type_code].
  - reflexivity.
  - apply subject_exact.
Qed.

Definition head_sort {n} (t : Term nat n) : nat :=
  match t with 𝓤 r => r | _ => 0 end.

Definition type_sort ρ l : nat :=
  head_sort (CatalogueHilbert.type_code_type (type_code ρ l)).

Theorem type_sort_exact ρ l :
  CatalogueHilbert.type_code_type (type_code ρ l) = 𝓤 (type_sort ρ l).
Proof.
  destruct l as [s|s|s|[p a b c d]]; [destruct s|destruct s|destruct s|destruct p];
    reflexivity.
Qed.

(** An actual Hilbert derivation: the original native typing judgment is
    neither a premise nor a source of this generated type axiom. *)
Theorem derive_freshened_type ρ l :
  CatalogueHilbert.Derives (relabel ρ (CatalogueHilbert.declared_type l))
    (𝓤 (type_sort ρ l)).
Proof.
  rewrite type_exact, <- type_sort_exact.
  apply CatalogueHilbert.derive_type_code.
Qed.

Print Assumptions subject_exact.
Print Assumptions type_exact.
Print Assumptions type_sort_exact.
Print Assumptions derive_freshened_type.
End CatalogueFreshening.
