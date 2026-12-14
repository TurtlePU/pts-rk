{-# OPTIONS --cubical --safe --guardedness #-}
module NativeUniverseCodeReflection where

-- The original native semantics validates fixed-rank universe-code reflection.
-- This is a proved target law, not an equation silently inserted into weak C.
open import PTSPrelude
import NativeNominalModel as Original
import NativeTotalDecoder as Total
import NominalOperations as N
import NominalModel
import NominalStructure as Structure
import NormalizedInference as I

module OriginalModel where
  open NominalModel.Model Original.native

  reflects : {Γ : Con} (r : Nat) (t u : Tm Γ)
    (p : tyOf {Γ} t ≡ (zero , universe {Γ} r))
    (q : tyOf {Γ} u ≡ (zero , universe {Γ} r))
    → El {Γ} r t p ≡ El {Γ} r u q → t ≡ u
  reflects {Γ} r t u p q e = cong (N.tm {Γ})
    (I.tm-path {t = N.rawTm t} {u = N.rawTm u} (cong Structure.code e))

module TotalModel where
  open NominalModel.Model Total.model

  reflects : {Γ : Con} (r : Nat) (t u : Tm Γ)
    (p : tyOf {Γ} t ≡ (zero , universe {Γ} r))
    (q : tyOf {Γ} u ≡ (zero , universe {Γ} r))
    → El {Γ} r t p ≡ El {Γ} r u q → t ≡ u
  reflects {Γ} r t u p q e = cong (N.tm {Γ})
    (I.tm-path {t = N.rawTm t} {u = N.rawTm u}
      (sym (Total.body-agrees {Γ} r t p) ∙ cong Structure.code e
        ∙ Total.body-agrees {Γ} r u q))
