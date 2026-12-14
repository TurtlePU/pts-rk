{-# OPTIONS --cubical --safe --guardedness #-}
module FunctionalDependentImage where

-- A source-free dependent relational image. Its ordinary fibre witnesses
-- derive totality, functionality and exact comparison with a chosen singleton.
-- This is not an assumption that a source interpreter preserves products.
open import PTSPrelude
open import Agda.Primitive using (lzero)
open import Cubical.Foundations.HLevels using (hProp)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT
import DisplayedImages as Image
import FunctionalDependentGraph as Dependent
import FunctionalSingletonPath as Singleton

module Graph {A : Set} {B : A → Set} {C : Set}
  (build : (a : A) → B a → C)
  (R : A → hProp lzero)
  (Q : (a : A) → fst (R a) → B a → Set) where

  relation : C → hProp lzero
  relation c = ∥ Σ A (λ a → Σ (fst (R a)) (λ p → Σ (B a)
    (λ b → Q a p b × (c ≡ build a b)))) ∥₁ , squash₁

  introduce : (a : A) (p : fst (R a)) (b : B a)
    → Q a p b → fst (relation (build a b))
  introduce a p b q = ∣ a , p , b , q , refl ∣₁

  module Selected (setC : isSet C)
    (unique : Image.Functional R) (chosen : Image.Total R)
    (section : (a : A) (p : fst (R a)) → Σ (B a) (Q a p))
    (unique-fibre : (a : A) (p : fst (R a)) (b c : B a)
      → Q a p b → Q a p c → b ≡ c) where
    private module Choice = Dependent.Assemble build R unique chosen Q section unique-fibre

    result : C
    result = Choice.result
    agrees : (a : A) (p : fst (R a)) (b : B a)
      → Q a p b → build a b ≡ result
    agrees = Choice.agrees

    chosen-member : fst (relation result)
    chosen-member = introduce (fst chosen) (snd chosen)
      (fst (section (fst chosen) (snd chosen)))
      (snd (section (fst chosen) (snd chosen)))
    total : Image.Total relation
    total = result , chosen-member
    canonical : (c : C) → fst (relation c) → c ≡ result
    canonical c = PT.rec (setC c result)
      (λ { (a , p , b , q , e) → e ∙ agrees a p b q })
    functional : Image.Functional relation
    functional c d p q = canonical c p ∙ sym (canonical d q)

    module Comparison = Singleton.Path setC relation functional total result refl
    singleton : (c : C) → Image.Singleton setC result c ≡ relation c
    singleton = Comparison.relation

    singleton-total : PathP (λ i → Image.Total (λ c → singleton c i))
      (result , refl) total
    singleton-total = Comparison.total
    singleton-functional : PathP (λ i → Image.Functional (λ c → singleton c i))
      (λ c d p q → p ∙ sym q) functional
    singleton-functional = Comparison.functional
