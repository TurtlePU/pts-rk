{-# OPTIONS --cubical --safe --guardedness #-}
module FunctionalRelationPath where

-- Equal selected values identify two functional proposition-valued graphs.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (isProp→PathP)
open import Cubical.Foundations.HLevels using (hProp; TypeOfHLevel≡; isPropΠ4)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Agda.Primitive using (lzero)
import DisplayedImages as Image

record Package (A : Set) : Set₁ where
  constructor package
  field
    graph : A → hProp lzero
    chosen : Image.Total graph
    unique : Image.Functional graph

module Between {A : Set} (setA : isSet A)
  (R S : A → hProp lzero)
  (r : Image.Total R) (s : Image.Total S)
  (ru : Image.Functional R) (su : Image.Functional S)
  (e : fst r ≡ fst s) where

  abstract
    relation : (x : A) → R x ≡ S x
    relation x = TypeOfHLevel≡ 1 (hPropExt (snd (R x)) (snd (S x))
      (λ p → subst (λ y → fst (S y)) (sym (ru x (fst r) p (snd r) ∙ e)) (snd s))
      (λ p → subst (λ y → fst (R y)) (sym (su x (fst s) p (snd s) ∙ sym e)) (snd r)))

  abstract
    member : PathP (λ i → fst (relation (e i) i)) (snd r) (snd s)
    member = isProp→PathP (λ i → snd (relation (e i) i)) (snd r) (snd s)

  abstract
    total : PathP (λ i → Image.Total (λ x → relation x i)) r s
    total = ΣPathP (e , isProp→PathP (λ i → snd (relation (e i) i)) (snd r) (snd s))

  abstract
    functional : PathP (λ i → Image.Functional (λ x → relation x i)) ru su
    functional = isProp→PathP (λ i → isPropΠ4 (λ x y _ _ → setA x y)) ru su

  abstract
    bundle : package R r ru ≡ package S s su
    bundle i = package (λ x → relation x i) (total i) (functional i)
