{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryOriginalAlignment where

-- Source type-code alignment. Universe-label injectivity is an explicit
-- separation property to be supplied by the completed native interpretation;
-- it is not inferred from a freely chosen source model or a typing oracle.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J)
open import Cubical.Data.Nat.Properties using (isSetℕ)
import BoundedReduction as Raw
import StrongCombinatory as C
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryOriginalViews as Views

fixed-rank : ∀ {Γ r} {A B : C.Ty Γ r}
  → _≡_ {A = C.RankedTy Γ} (r , A) (r , B) → A ≡ B
fixed-rank {Γ} {r} {A} {B} p = subst
  (λ q → PathP (λ i → C.Ty Γ (q i)) A B)
  (isSetℕ r r (cong fst p) refl) (λ i → snd (p i))

along-rank : ∀ {Γ a b} (p : a ≡ b) (A : C.Ty Γ a) (B : C.Ty Γ b)
  → Codes.code A ≡ Codes.code B → _≡_ {A = C.RankedTy Γ} (a , A) (b , B)
along-rank {Γ} {a} p A B e = J
  (λ b p → (B : C.Ty Γ b) → Codes.code A ≡ Codes.code B
    → _≡_ {A = C.RankedTy Γ} (a , A) (b , B))
  (λ B e i → a , Views.type-code-injective A B e i) p B e

UniverseLabels : Set
UniverseLabels = ∀ {Γ a b} → _≡_ {A = C.Ty Γ zero} (C.U a) (C.U b) → a ≡ b

module Separated (labels : UniverseLabels) where
  code-rank : ∀ {Γ a b} (A : C.Ty Γ a) (B : C.Ty Γ b)
    → Codes.code A ≡ Codes.code B → a ≡ b
  code-rank A B e = labels (fixed-rank (sym (Codes.sorted A)
    ∙ cong C.tyOf e ∙ Codes.sorted B))

  ranked-code-injective : ∀ {Γ} (A B : C.RankedTy Γ)
    → Codes.code (snd A) ≡ Codes.code (snd B) → A ≡ B
  ranked-code-injective (a , A) (b , B) e = along-rank (code-rank A B e) A B e

import CombinatoryOriginalGraph as G
import CombinatoryQuotientAbstraction as Lambda
open import Cubical.Foundations.Prelude using (substRefl)

extension : ∀ {Γ} → C.RankedTy Γ → C.Con
extension {Γ} A = C.ext Γ (snd A)

family-over : ∀ {Γ} → C.RankedTy Γ → Set
family-over A = C.RankedTy (extension A)

body-over : ∀ {Γ} → C.RankedTy Γ → Set
body-over A = C.Tm (extension A)

move-family : ∀ {Γ} {A B : C.RankedTy Γ} → A ≡ B → family-over A → family-over B
move-family p = subst family-over p

move-body : ∀ {Γ} {A B : C.RankedTy Γ} → A ≡ B → body-over A → body-over B
move-body p = subst body-over p

-- The original body index stays literal while its source context changes.
family-graph : ∀ {n Γ} (ν : G.Environment n Γ) {A B : C.RankedTy Γ}
  (p : A ≡ B) (E : family-over A) {raw}
  → G.Graph (C.extendEnv ν (snd A)) raw (Codes.code (snd E))
  → G.Graph (C.extendEnv ν (snd B)) raw (Codes.code (snd (move-family p E)))
family-graph {Γ = Γ} ν {A} p E {raw} g = J
  (λ B p → G.Graph (C.extendEnv ν (snd B)) raw (Codes.code (snd (move-family p E))))
  (G.at-value (cong (λ F → Codes.code (snd F))
    (sym (substRefl {B = family-over {Γ}} E))) g) p

body-graph : ∀ {n Γ} (ν : G.Environment n Γ) {A B : C.RankedTy Γ}
  (p : A ≡ B) (t : body-over A) {raw}
  → G.Graph (C.extendEnv ν (snd A)) raw t
  → G.Graph (C.extendEnv ν (snd B)) raw (move-body p t)
body-graph {Γ = Γ} ν {A} p t {raw} g = J
  (λ B p → G.Graph (C.extendEnv ν (snd B)) raw (move-body p t))
  (G.at-value (sym (substRefl {B = body-over {Γ}} t)) g) p

product-code : ∀ {Γ} (A : C.RankedTy Γ) → family-over A → C.Tm Γ
product-code A E = Codes.code (C.Pi (snd A) (snd E))

product-congruence : ∀ {Γ} {A B : C.RankedTy Γ}
  {E : family-over A} {F : family-over B} (p : A ≡ B)
  → PathP (λ i → family-over (p i)) E F → product-code A E ≡ product-code B F
product-congruence p q i = product-code (p i) (q i)

abstraction-congruence : ∀ {Γ} {A B : C.RankedTy Γ}
  {t : body-over A} {u : body-over B} (p : A ≡ B)
  → PathP (λ i → body-over (p i)) t u
  → Lambda.abstraction (snd A) t ≡ Lambda.abstraction (snd B) u
abstraction-congruence p q i = Lambda.abstraction (snd (p i)) (q i)

-- No unrestricted Graph functionality is asserted here. In its application
-- case, equal subjects alone do not supply equality of arbitrary Ap result
-- classifiers. The recursive graphs do not retain classifier graphs for
-- their function/argument children. That alignment must be derived by the
-- concrete represented-original completeness bridge, not by Pi cancellation.

open import Cubical.Foundations.Prelude using (toPathP)

product-along : ∀ {Γ} {A B : C.RankedTy Γ} (p : A ≡ B) (E : family-over A)
  → product-code A E ≡ product-code B (move-family p E)
product-along p E = product-congruence p (toPathP refl)

abstraction-along : ∀ {Γ} {A B : C.RankedTy Γ} (p : A ≡ B) (t : body-over A)
  → Lambda.abstraction (snd A) t ≡ Lambda.abstraction (snd B) (move-body p t)
abstraction-along p t = abstraction-congruence p (toPathP refl)

record ProductAt {n Γ} (ν : G.Environment n Γ) (A : Raw.Raw Nat n)
  (B : Raw.Raw Nat (suc n)) (D : C.RankedTy Γ) (v : C.Tm Γ) : Set where
  constructor product-at
  field
    family : family-over D
    domain-graph : G.Graph ν A (Codes.code (snd D))
    family-witness : G.Graph (C.extendEnv ν (snd D)) B (Codes.code (snd family))
    value : v ≡ product-code D family

module Retarget (labels : UniverseLabels) where
  private module SeparatedCodes = Separated labels

  product : ∀ {n Γ} {ν : G.Environment n Γ} {A : Raw.Raw Nat n}
    {B : Raw.Raw Nat (suc n)} {v : C.Tm Γ}
    (view : Views.ProductView ν A B v) (D : C.RankedTy Γ)
    → Codes.code (Views.ProductView.domain view) ≡ Codes.code (snd D)
    → ProductAt ν A B D v
  product {ν = ν} view D e = product-at
    (move-family p E) (G.at-value e (Views.ProductView.domain-graph view))
    (family-graph ν p E (Views.ProductView.family-graph view))
    (Views.ProductView.value view ∙ product-along p E)
    where
    A = Views.ProductView.domain-rank view , Views.ProductView.domain view
    E = Views.ProductView.family-rank view , Views.ProductView.family view
    p : A ≡ D
    p = SeparatedCodes.ranked-code-injective A D e
