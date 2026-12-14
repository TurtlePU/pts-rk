{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryArgumentRealization where

-- Relate the pure SNOC argument data to actual source tuple projections.
-- This relation records only realization of the supplied arguments.
open import PTSPrelude
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryPrefixReannotation as P
import CatalogueStages as St
import CombinatoryCatalogueNaturality as N
open import SCoherence using (snd-natural)
open C.Catalogue using (Telescope; done; step; end; base-sub)

private variable Γ Δ Θ : C.Con

data Values (Γ : C.Con) : Set where
  empty : Values Γ
  snoc : Values Γ → C.Tm Γ → Values Γ

length : Values Γ → Nat
length empty = zero
length (snoc xs x) = suc (length xs)

prepend : C.Tm Γ → Values Γ → Values Γ
prepend x empty = snoc empty x
prepend x (snoc xs y) = snoc (prepend x xs) y

prepend-length : (x : C.Tm Γ) (xs : Values Γ) → length (prepend x xs) ≡ suc (length xs)
prepend-length x empty = refl
prepend-length x (snoc xs y) = cong suc (prepend-length x xs)

map : (C.Tm Γ → C.Tm Δ) → Values Γ → Values Δ
map f empty = empty
map f (snoc xs x) = snoc (map f xs) (f x)

map-prepend : (f : C.Tm Γ → C.Tm Δ) (x : C.Tm Γ) (xs : Values Γ)
  → map f (prepend x xs) ≡ prepend (f x) (map f xs)
map-prepend f x empty = refl
map-prepend f x (snoc xs y) = cong (λ zs → snoc zs (f y)) (map-prepend f x xs)

values : ∀ {n} {rs : St.Ranks n} (T : Telescope Δ rs) → C.Sub Γ (end T) → Values Γ
values done σ = empty
values (step A T) σ = prepend (C.sndS (base-sub T σ)) (values T σ)

values-length : ∀ {n} {rs : St.Ranks n} (T : Telescope Δ rs) (σ : C.Sub Γ (end T))
  → length (values T σ) ≡ n
values-length done σ = refl
values-length (step A T) σ = prepend-length (C.sndS (base-sub T σ)) (values T σ)
  ∙ cong suc (values-length T σ)

values-natural : ∀ {n} {rs : St.Ranks n} (T : Telescope Δ rs)
  (σ : C.Sub Γ (end T)) (τ : C.Sub Θ Γ)
  → map (λ t → C.subTm t τ) (values T σ) ≡ values T (C.comp σ τ)
values-natural done σ τ = refl
values-natural (step A T) σ τ = map-prepend (λ t → C.subTm t τ)
  (C.sndS (base-sub T σ)) (values T σ)
  ∙ cong₂ prepend
      (sym (snd-natural (base-sub T σ) τ)
        ∙ cong C.sndS (sym (N.base-natural T σ τ)))
      (values-natural T σ τ)

data Realizes {n : Nat} (Ω : A.CatalogueSource.Context n)
  : P.Arguments n → Values (A.CatalogueSource.world Ω) → Set where
  empty-values : Realizes Ω P.empty empty
  snoc-values : ∀ {xs vs x v} → Realizes Ω xs vs
    → A.CatalogueSource.Realizes Ω x v → Realizes Ω (P.snoc xs x) (snoc vs v)

realized-length : ∀ {n} {Ω : A.CatalogueSource.Context n} {xs vs}
  → Realizes Ω xs vs → P.length xs ≡ length vs
realized-length empty-values = refl
realized-length (snoc-values ds d) = cong suc (realized-length ds)

Tuple : ∀ {n k} (Ω : A.CatalogueSource.Context n) {rs : St.Ranks k}
  (T : Telescope Δ rs) → C.Sub (A.CatalogueSource.world Ω) (end T) → P.Arguments n → Set
Tuple Ω T σ xs = Realizes Ω xs (values T σ)

tuple-length : ∀ {n k} {Ω : A.CatalogueSource.Context n} {rs : St.Ranks k}
  (T : Telescope Δ rs) (σ : C.Sub (A.CatalogueSource.world Ω) (end T)) {xs}
  → Tuple Ω T σ xs → P.length xs ≡ k
tuple-length T σ d = realized-length d ∙ values-length T σ
