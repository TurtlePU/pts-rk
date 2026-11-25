{-# OPTIONS --cubical --safe --guardedness #-}
module FunctionalSingletonPath where

-- A known member of a functional propositional relation identifies it with
-- a singleton, retaining the chosen totality and uniqueness endpoint proofs.
open import PTSPrelude
open import Agda.Primitive using (lzero)
open import Cubical.Foundations.Prelude using (isProp→PathP)
open import Cubical.Foundations.HLevels using (hProp; TypeOfHLevel≡; isPropΠ)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Sigma using (ΣPathP)
import DisplayedImages as Image

module Path {A : Set} (setA : isSet A) (R : A → hProp lzero)
  (unique : Image.Functional R) (chosen : Image.Total R)
  (x : A) (agrees : x ≡ fst chosen) where

  relation : (y : A) → Image.Singleton setA x y ≡ R y
  relation y = TypeOfHLevel≡ 1 (hPropExt (setA y x) (snd (R y))
    (λ p → subst (λ z → fst (R z)) (sym (p ∙ agrees)) (snd chosen))
    (λ p → unique y (fst chosen) p (snd chosen) ∙ sym agrees))

  total : PathP (λ i → Image.Total (λ y → relation y i)) (x , refl) chosen
  total = ΣPathP (agrees , isProp→PathP
    (λ i → snd (relation (agrees i) i)) refl (snd chosen))

  functional : PathP (λ i → Image.Functional (λ y → relation y i))
    (λ y z p q → p ∙ sym q) unique
  functional = isProp→PathP
    (λ i → isPropΠ (λ y → isPropΠ (λ z → isPropΠ (λ _ → isPropΠ (λ _ → setA y z)))))
    (λ y z p q → p ∙ sym q) unique
