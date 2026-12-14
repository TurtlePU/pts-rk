{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedValueEquality where

-- A canonical subject code determines the whole inferred value. Equality
-- is decided by source syntax comparison, including every annotation.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J)
open import Cubical.Data.Maybe using (Maybe; just; nothing; ¬just≡nothing)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import CombinatoryCheckedNormal
import CombinatoryCheckedValues as Values
import CombinatoryCheckedNativeQuotation as Public
import CombinatoryCheckedNativeRetraction as Original
import CombinatoryNativeQuotationLaws as Laws
import CombinatoryCodeComparison as Code
import CombinatoryStrictComparison as Strict
import NativeTyping as Native
import NativeInversion as Inversion
private variable n : Nat

subject : {Γ : Con n} → Values.Value Γ → _
subject v = Tm.code (Values.Value.term v)

beta-complete : (Γ : Con n) (v w : Values.Value Γ)
  → Native.Beta (Original.read v) (Original.read w) → v ≡ w
beta-complete Γ v w eq = sym (Original.pack-witness Γ v)
  ∙ Public.complete Γ (Original.witness v) (Original.witness w) eq ∙ Original.pack-witness Γ w

beta-reflect : {Γ : Con n} {v w : Values.Value Γ}
  → v ≡ w → Native.Beta (Original.read v) (Original.read w)
beta-reflect eq = Inversion.beta-path (cong Original.read eq)

subject-injective : (Γ : Con n) (v w : Values.Value Γ) → subject v ≡ subject w → v ≡ w
subject-injective Γ v w eq = beta-complete Γ v w (Laws.reflect (Original.witness v) (Original.witness w) eq)

private
  decide-with : (Γ : Con n) (v w : Values.Value Γ)
    (c : Maybe (Strict._≡ᵇ_ (subject v) (subject w))) → Code.compare (subject v) (subject w) ≡ c → Dec (v ≡ w)
  decide-with Γ v w (just e) match = yes (subject-injective Γ v w (Strict.path e))
  decide-with Γ v w nothing match = no (λ p → J
    (λ w _ → Code.compare (subject v) (subject w) ≡ nothing → ⊥)
    (λ bad → ¬just≡nothing (sym (Code.self (subject v)) ∙ bad)) p match)

equal? : (Γ : Con n) (v w : Values.Value Γ) → Dec (v ≡ w)
equal? Γ v w = decide-with Γ v w (Code.compare (subject v) (subject w)) refl
