{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryOriginalViews where

-- Invert the original syntax index of its source graph, rather than cancel
-- an equality of source Pi types. A typing fold can retain this graph for
-- its classifier and recover the exact domain/body in its application case.
open import PTSPrelude
open import Cubical.Data.Unit using (Unit; tt)
import BoundedReduction as Raw
import StrongCombinatory as C
import CombinatoryOriginalGraph as G
import CombinatoryQuotientTypeCodes as Codes
private variable n : Nat
private variable Γ : C.Con

record ProductView (ν : G.Environment n Γ) (A : Raw.Raw Nat n)
  (B : Raw.Raw Nat (suc n)) (t : C.Tm Γ) : Set where
  constructor product-view
  field
    domain-rank family-rank : Nat
    domain : C.Ty Γ domain-rank
    family : C.Ty (C.ext Γ domain) family-rank
    domain-graph : G.Graph ν A (Codes.code domain)
    family-graph : G.Graph (C.extendEnv ν domain) B (Codes.code family)
    value : t ≡ Codes.code (C.Pi domain family)

private
  UniverseCase : (raw : Raw.Raw Nat n) → C.Tm Γ → Set
  UniverseCase (Raw.U r) t = t ≡ C.univ r
  UniverseCase (Raw.var i) t = Unit
  UniverseCase (Raw.pi A B) t = Unit
  UniverseCase (Raw.lam A b) t = Unit
  UniverseCase (Raw.app f x) t = Unit

  universe-case : {ν : G.Environment n Γ} {raw : Raw.Raw Nat n} {t : C.Tm Γ}
    → G.Graph ν raw t → UniverseCase raw t
  universe-case (G.universe r) = refl
  universe-case (G.variable-term i) = tt
  universe-case (G.product D E d e) = tt
  universe-case (G.abstraction D t d e) = tt
  universe-case (G.application d f x) = tt

  ProductCase : (ν : G.Environment n Γ) → Raw.Raw Nat n → C.Tm Γ → Set
  ProductCase ν (Raw.pi A B) t = ProductView ν A B t
  ProductCase ν (Raw.U r) t = Unit
  ProductCase ν (Raw.var i) t = Unit
  ProductCase ν (Raw.lam A b) t = Unit
  ProductCase ν (Raw.app f x) t = Unit

  product-case : {ν : G.Environment n Γ} {raw : Raw.Raw Nat n} {t : C.Tm Γ}
    → G.Graph ν raw t → ProductCase ν raw t
  product-case (G.universe r) = tt
  product-case (G.variable-term i) = tt
  product-case (G.product {a = a} {b = b} D E d e) = product-view a b D E d e refl
  product-case (G.abstraction D t d e) = tt
  product-case (G.application d f x) = tt

universe : {ν : G.Environment n Γ} {r : Nat} {t : C.Tm Γ}
  → G.Graph ν (Raw.U r) t → t ≡ C.univ r
universe = universe-case

product : {ν : G.Environment n Γ} {A : Raw.Raw Nat n}
  {B : Raw.Raw Nat (suc n)} {t : C.Tm Γ}
  → G.Graph ν (Raw.pi A B) t → ProductView ν A B t
product = product-case

import CombinatoryLogical as Logical

-- Universe codes are faithful at each fixed rank, by decode-code alone.
-- This does not assert universe-rank injectivity or source Pi cancellation.
type-code-injective : {r : Nat} (A B : C.Ty Γ r)
  → Codes.code A ≡ Codes.code B → A ≡ B
type-code-injective {r = r} A B p = sym (Codes.decoded A)
  ∙ Logical.El-cong r p (Codes.sorted A) (Codes.sorted B) ∙ Codes.decoded B

universe-classifier : {ν : G.Environment n Γ} {r : Nat} (A : C.Ty Γ zero)
  → G.Graph ν (Raw.U r) (Codes.code A) → A ≡ C.U r
universe-classifier {r = r} A g = type-code-injective A (C.U r)
  (universe g ∙ sym (Codes.code-universe r))
