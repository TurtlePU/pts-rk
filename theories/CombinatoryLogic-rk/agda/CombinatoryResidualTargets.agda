{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryResidualTargets where

-- The residual type is a redundant literal child. Each full endpoint fibre
-- is contractible, and its decoder path is exactly the old public equation.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (isContr)
import StrongCombinatory as C
import CombinatoryDecodingTargets as Targets
import CatalogueBasis as B
import CatalogueStages as St
import FiniteSyntax as F
private module T = C.Catalogue

type-exact : ∀ {Γ r} {A B : C.Ty Γ r} → C.TypeExact A B → B ≡ A
type-exact C.type-exact = refl

type-canonical : ∀ {Γ r} (A : C.Ty Γ r) (p : Σ (C.Ty Γ r) (C.TypeExact A))
  → p ≡ (A , C.type-exact)
type-canonical A (B , C.type-exact) = refl

module Full {Γ : C.Con} (h : B.Atom) (g : C.ClassifierGuard h)
  (e : F.Fin (suc (St.arity h))) (σ : C.FullTuple h g e Γ) (ds : C.FullArgs h g e σ) where
  module Old = Targets.Full h g e σ ds
  Package : Set
  Package = Σ (C.Tm Γ) (λ t → Σ (C.Ty Γ Old.rank) (C.FullTarget h g e σ ds t))
  center : Package
  center = Old.subject , Old.target , C.full-target
  canonical : (p : Package) → p ≡ center
  canonical (t , D , C.full-target-with R C.type-exact) = refl
  contractible : isContr Package
  contractible = center , λ p → sym (canonical p)

  derived : (t : C.Tm Γ) (p : C.tyOf t ≡ (zero , C.U Old.rank))
    (D : C.Ty Γ Old.rank) (c : C.FullTarget h g e σ ds t D)
    (θ : C.Con) (cθ : C.FullContext h g e θ)
    (χ : T.TupleChildren (T.prefix (T.fixed h g) e) σ
      (C.subTm (C.exposure (St.full h e) g) C.eps) ds)
    → C.decode-exposure-full-traced h g e σ ds t p D c θ cθ χ ≡ Old.derived t p D c
  derived t p D c θ cθ χ = C.setTy _ _ _ _

module Sort {Γ : C.Con} (h : B.Atom) (g : C.ClassifierGuard h)
  (k : F.Fin (suc (St.arity h))) (e : F.Fin (suc (St.index k))) (d : Nat)
  (σ : C.SortTuple h g k e Γ) (ds : C.SortArgs h g k e d σ) where
  module Old = Targets.Sort h g k e d σ ds
  Package : Set
  Package = Σ (C.Tm Γ) (λ t → Σ (C.Ty Γ Old.rank) (C.SortTarget h g k e d σ ds t))
  center : Package
  center = Old.subject , Old.target , C.sort-target
  canonical : (p : Package) → p ≡ center
  canonical (t , D , C.sort-target-with R C.type-exact) = refl
  contractible : isContr Package
  contractible = center , λ p → sym (canonical p)

  derived : (t : C.Tm Γ) (p : C.tyOf t ≡ (zero , C.U Old.rank))
    (D : C.Ty Γ Old.rank) (c : C.SortTarget h g k e d σ ds t D)
    (θ : C.Con) (cθ : C.SortContext h g k e θ)
    (χ : T.TupleChildren (T.prefix (T.prefix (T.fixed h g) k) e) σ
      (C.subTm (C.exposure (St.sort-tail h k e d) g) C.eps) ds)
    → C.decode-exposure-sort-traced h g k e d σ ds t p D c θ cθ χ ≡ Old.derived t p D c
  derived t p D c θ cθ χ = C.setTy _ _ _ _

module Domain {Γ : C.Con} (h : B.Atom) (g : C.ClassifierGuard h)
  (j : F.Fin (St.arity h)) (e : F.Fin (suc (St.index j)))
  (σ : C.DomainTuple h g j e Γ) (ds : C.DomainArgs h g j e σ) where
  module Old = Targets.Domain h g j e σ ds
  Package : Set
  Package = Σ (C.Tm Γ) (λ t → Σ (C.Ty Γ Old.rank) (C.DomainTarget h g j e σ ds t))
  center : Package
  center = Old.subject , Old.target , C.domain-target
  canonical : (p : Package) → p ≡ center
  canonical (t , D , C.domain-target-with R C.type-exact) = refl
  contractible : isContr Package
  contractible = center , λ p → sym (canonical p)

  derived : (t : C.Tm Γ) (p : C.tyOf t ≡ (zero , C.U Old.rank))
    (D : C.Ty Γ Old.rank) (c : C.DomainTarget h g j e σ ds t D)
    (θ : C.Con) (cθ : C.DomainContext h g j e θ)
    (χ : T.TupleChildren (T.prefix (T.domain-telescope (T.fixed h g) j) e) σ
      (C.subTm (C.exposure (St.domain-prefix h j e) g) C.eps) ds)
    → C.decode-exposure-domain-traced h g j e σ ds t p D c θ cθ χ ≡ Old.derived t p D c
  derived t p D c θ cθ χ = C.setTy _ _ _ _
