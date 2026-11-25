{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryContextShape where

-- Contexts have only empty/extension points and set truncation. Their exact
-- dependent predecessor can therefore be recovered without a native model.
open import PTSPrelude
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (isOfHLevelMaybe; just-inj)
import StrongCombinatory as C

Extension : Set
Extension = Σ C.Con C.RankedTy

extension-set : isSet Extension
extension-set = isSetΣ C.setCon (λ _ → C.rankedSet)

Shape : Set
Shape = Maybe Extension

shape-set : isSet Shape
shape-set = isOfHLevelMaybe zero extension-set

shape : C.Con → Shape
shape C.empty' = nothing
shape (C.ext' {r = r} Γ A) = just (Γ , r , A)
shape (C.setCon Γ Δ p q i j) = shape-set (shape Γ) (shape Δ) (cong shape p) (cong shape q) i j

extension-injective : ∀ {Γ Δ a b} {A : C.Ty Γ a} {B : C.Ty Δ b}
  → C.ext Γ A ≡ C.ext Δ B → (Γ , a , A) ≡ (Δ , b , B)
extension-injective e = just-inj _ _ (cong shape e)

predecessor : ∀ {Γ Δ a b} {A : C.Ty Γ a} {B : C.Ty Δ b}
  → C.ext Γ A ≡ C.ext Δ B → Γ ≡ Δ
predecessor e = cong fst (extension-injective e)
