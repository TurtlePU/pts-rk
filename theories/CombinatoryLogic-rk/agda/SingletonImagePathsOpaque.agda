{-# OPTIONS --cubical --safe --guardedness #-}
module SingletonImagePathsOpaque where
open import PTSPrelude
open import Cubical.Foundations.Prelude using (isProp→PathP)
open import Cubical.Foundations.HLevels using (hProp; isPropΠ4)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
import DisplayedImages as Image

module Path {A B : Set} (setA : isSet A) (setB : isSet B)
  (f : A → B) (a : A) (b : B) (p : f a ≡ b) where

  abstract
    image-path : (y : B) → Image.Image (Image.Singleton setA a) f y
      ≡ Image.Singleton setB b y
    image-path y = Image.image-singleton setA setB f a y
      ∙ cong (λ z → Image.Singleton setB z y) p

    total-path : PathP (λ i → Σ B (λ y → fst (image-path y i)))
      (f a , ∣ a , refl , refl ∣₁) (b , refl)
    total-path i = p i , isProp→PathP (λ j → snd (image-path (p j) j))
      ∣ a , refl , refl ∣₁ refl i

    functional-path : (old : Image.Functional (Image.Image (Image.Singleton setA a) f))
      → PathP (λ i → Image.Functional (λ y → image-path y i))
        old (λ x y p q → p ∙ sym q)
    functional-path old = isProp→PathP
      (λ i → isPropΠ4 (λ x y _ _ → setB x y)) old (λ x y p q → p ∙ sym q)
