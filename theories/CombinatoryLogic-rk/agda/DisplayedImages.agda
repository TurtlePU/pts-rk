{-# OPTIONS --cubical --safe --guardedness #-}
module DisplayedImages where

-- Propositional relational images for displayed interpretations.
-- These lemmas transport existing totality/functionality, never assume an
-- interpreter or recurse on a synthesized source type.
open import PTSPrelude
open import Agda.Primitive using (lzero)
open import Cubical.Foundations.Prelude using (isContr)
open import Cubical.Foundations.HLevels using (hProp; TypeOfHLevel≡)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT

private
  variable A B C : Set

Image : (A → hProp lzero) → (A → B) → B → hProp lzero
Image R f b = ∥ Σ _ (λ a → fst (R a) × (b ≡ f a)) ∥₁ , squash₁

image-intro : (R : A → hProp lzero) (f : A → B)
  (a : A) (b : B) → fst (R a) → b ≡ f a → fst (Image R f b)
image-intro R f a b ra p = ∣ a , ra , p ∣₁

private
  prop-path : (P Q : hProp lzero) → (fst P → fst Q)
    → (fst Q → fst P) → P ≡ Q
  prop-path P Q f g = TypeOfHLevel≡ 1
    (hPropExt (snd P) (snd Q) f g)

image-id : (R : A → hProp lzero) (a : A)
  → Image R (λ x → x) a ≡ R a
image-id R a = prop-path (Image R (λ x → x) a) (R a)
  (PT.rec (snd (R a)) (λ { (x , rx , p) → subst (λ y → fst (R y)) (sym p) rx }))
  (λ ra → ∣ a , ra , refl ∣₁)

image-compose : (R : A → hProp lzero) (f : A → B) (g : B → C) (c : C)
  → Image (Image R f) g c ≡ Image R (λ a → g (f a)) c
image-compose R f g c = prop-path _ _
  (PT.rec squash₁ (λ { (b , rb , q) → PT.map
    (λ { (a , ra , p) → a , ra , q ∙ cong g p }) rb }))
  (PT.map (λ { (a , ra , p) → f a , ∣ a , ra , refl ∣₁ , p }))

image-cong : (R : A → hProp lzero) (f g : A → B)
  → ((a : A) → f a ≡ g a) → (b : B) → Image R f b ≡ Image R g b
image-cong R f g e b = prop-path _ _
  (PT.map (λ { (a , ra , p) → a , ra , p ∙ e a }))
  (PT.map (λ { (a , ra , p) → a , ra , p ∙ sym (e a) }))

Singleton : isSet A → A → A → hProp lzero
Singleton setA a x = (x ≡ a) , setA x a

image-singleton : (setA : isSet A) (setB : isSet B)
  (f : A → B) (a : A) (b : B)
  → Image (Singleton setA a) f b ≡ Singleton setB (f a) b
image-singleton setA setB f a b = prop-path _ _
  (PT.rec (setB b (f a)) (λ { (x , p , q) → q ∙ cong f p }))
  (λ p → ∣ a , refl , p ∣₁)

Total : (A → hProp lzero) → Set
Total R = Σ _ (λ a → fst (R a))

Functional : (A → hProp lzero) → Set
Functional R = ∀ a b → fst (R a) → fst (R b) → a ≡ b

image-total : (R : A → hProp lzero) (f : A → B)
  → Total R → Total (Image R f)
image-total R f (a , ra) = f a , ∣ a , ra , refl ∣₁

image-functional : (setB : isSet B) (R : A → hProp lzero) (f : A → B)
  → Functional R → Functional (Image R f)
image-functional setB R f unique b c = PT.rec2 (setB b c)
  (λ { (x , rx , p) (y , ry , q) → p ∙ cong f (unique x y rx ry) ∙ sym q })

image-contractible : (setB : isSet B) (R : A → hProp lzero) (f : A → B)
  → Total R → Functional R → isContr (Total (Image R f))
image-contractible setB R f total unique = image-total R f total , λ u →
  Σ≡Prop (λ _ → squash₁) (image-functional setB R f unique _ _
    (snd (image-total R f total)) (snd u))
