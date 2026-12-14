{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDecodingTargets where

-- Singleton elimination recovers exactly the old literal endpoints. Every
-- guarded primitive path is the old public decoding law at those endpoints.
open import PTSPrelude
open import Cubical.Data.Sigma using (_×_)
open import FiniteSyntax using (Fin)
import StrongCombinatory as C
import CatalogueBasis as Basis
import CatalogueStages as St

module Full {Γ : C.Con} (h : Basis.Atom) (g : C.ClassifierGuard h)
  (e : Fin (suc (St.arity h))) (σ : C.FullTuple h g e Γ) (ds : C.FullArgs h g e σ) where
  rank : Nat
  rank = St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e
  subject : C.Tm Γ
  subject = C.fullRun h g e σ ds
  target : C.Ty Γ rank
  target = C.subTy (C.Catalogue.remaining (C.Catalogue.fixed h g) (C.Catalogue.tail h g) e) σ

  exact : {t : C.Tm Γ} {D : C.Ty Γ rank}
    → C.FullTarget h g e σ ds t D → (t ≡ subject) × (D ≡ target)
  exact (C.full-target-with R C.type-exact) = refl , refl

  derived : (t : C.Tm Γ) (p : C.tyOf t ≡ (zero , C.U rank))
    (D : C.Ty Γ rank) → C.FullTarget h g e σ ds t D → C.El rank t p ≡ D
  derived t p D (C.full-target-with R C.type-exact) = C.decode-exposure-full h g e σ ds p

  agrees : (t : C.Tm Γ) (p : C.tyOf t ≡ (zero , C.U rank))
    (D : C.Ty Γ rank) (c : C.FullTarget h g e σ ds t D)
    → C.decode-exposure-full-guarded h g e σ ds t p D c ≡ derived t p D c
  agrees t p D c = C.setTy (C.El rank t p) D
    (C.decode-exposure-full-guarded h g e σ ds t p D c) (derived t p D c)

module Sort {Γ : C.Con} (h : Basis.Atom) (g : C.ClassifierGuard h)
  (k : Fin (suc (St.arity h))) (e : Fin (suc (St.index k))) (d : Nat)
  (σ : C.SortTuple h g k e Γ) (ds : C.SortArgs h g k e d σ) where
  rank : Nat
  rank = St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e
  subject : C.Tm Γ
  subject = C.sortRun h g k e d σ ds
  target : C.Ty Γ rank
  target = C.subTy (C.Catalogue.remaining (C.Catalogue.prefix (C.Catalogue.fixed h g) k) (C.U d) e) σ

  exact : {t : C.Tm Γ} {D : C.Ty Γ rank}
    → C.SortTarget h g k e d σ ds t D → (t ≡ subject) × (D ≡ target)
  exact (C.sort-target-with R C.type-exact) = refl , refl

  derived : (t : C.Tm Γ) (p : C.tyOf t ≡ (zero , C.U rank))
    (D : C.Ty Γ rank) → C.SortTarget h g k e d σ ds t D → C.El rank t p ≡ D
  derived t p D (C.sort-target-with R C.type-exact) = C.decode-exposure-sort h g k e d σ ds p

  agrees : (t : C.Tm Γ) (p : C.tyOf t ≡ (zero , C.U rank))
    (D : C.Ty Γ rank) (c : C.SortTarget h g k e d σ ds t D)
    → C.decode-exposure-sort-guarded h g k e d σ ds t p D c ≡ derived t p D c
  agrees t p D c = C.setTy (C.El rank t p) D
    (C.decode-exposure-sort-guarded h g k e d σ ds t p D c) (derived t p D c)

module Domain {Γ : C.Con} (h : Basis.Atom) (g : C.ClassifierGuard h)
  (j : Fin (St.arity h)) (e : Fin (suc (St.index j)))
  (σ : C.DomainTuple h g j e Γ) (ds : C.DomainArgs h g j e σ) where
  rank : Nat
  rank = St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e
  subject : C.Tm Γ
  subject = C.domainRun h g j e σ ds
  target : C.Ty Γ rank
  target = C.subTy (C.Catalogue.remaining (C.Catalogue.domain-telescope (C.Catalogue.fixed h g) j) (C.Catalogue.domain-type (C.Catalogue.fixed h g) j) e) σ

  exact : {t : C.Tm Γ} {D : C.Ty Γ rank}
    → C.DomainTarget h g j e σ ds t D → (t ≡ subject) × (D ≡ target)
  exact (C.domain-target-with R C.type-exact) = refl , refl

  derived : (t : C.Tm Γ) (p : C.tyOf t ≡ (zero , C.U rank))
    (D : C.Ty Γ rank) → C.DomainTarget h g j e σ ds t D → C.El rank t p ≡ D
  derived t p D (C.domain-target-with R C.type-exact) = C.decode-exposure-domain h g j e σ ds p

  agrees : (t : C.Tm Γ) (p : C.tyOf t ≡ (zero , C.U rank))
    (D : C.Ty Γ rank) (c : C.DomainTarget h g j e σ ds t D)
    → C.decode-exposure-domain-guarded h g j e σ ds t p D c ≡ derived t p D c
  agrees t p D c = C.setTy (C.El rank t p) D
    (C.decode-exposure-domain-guarded h g j e σ ds t p D c) (derived t p D c)

module Classifier (h : Basis.Atom) (g : C.ClassifierGuard h) where
  rank : Nat
  rank = Basis.rank h
  subject : C.Tm C.empty
  subject = C.classifier h g
  target : C.Ty C.empty rank
  target = C.classifierType h g

  exact : {t : C.Tm C.empty} {D : C.Ty C.empty rank}
    → C.ClassifierTarget h g t D → (t ≡ subject) × (D ≡ target)
  exact C.classifier-target = refl , refl

  derived : (t : C.Tm C.empty) (p : C.tyOf t ≡ (zero , C.U rank))
    (D : C.Ty C.empty rank) → C.ClassifierTarget h g t D → C.El rank t p ≡ D
  derived t p D C.classifier-target = C.decode-classifier h g p

  agrees : (t : C.Tm C.empty) (p : C.tyOf t ≡ (zero , C.U rank))
    (D : C.Ty C.empty rank) (c : C.ClassifierTarget h g t D)
    → C.decode-classifier-guarded h g t p D c ≡ derived t p D c
  agrees t p D c = C.setTy (C.El rank t p) D
    (C.decode-classifier-guarded h g t p D c) (derived t p D c)

