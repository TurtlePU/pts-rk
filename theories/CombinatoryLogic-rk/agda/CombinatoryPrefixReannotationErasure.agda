{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryPrefixReannotationErasure where

-- Metadata reconstruction does not alter the binder-free executable spine.
open import PTSPrelude
open import FiniteSyntax using (fsuc)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (just-inj)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans; ≤-sucℕ)
import CatalogueStages as S
import CombinatoryAnnotatedCode as A
import CombinatoryRawBracket as Raw
import DependentBracketImages as I
open import CombinatoryPrefixReannotation
open import CombinatoryPrefixReannotationProofs
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

spine : I.Code n → Arguments n → I.Code n
spine f empty = f
spine f (snoc xs x) = I._·_ (spine f xs) (Raw.erase x)

erase-success : (h : Head) (xs : Arguments n) → length xs ≤ arity (classifier h)
  → S.map-maybe Raw.erase (annotate h xs) ≡ just (spine (Raw.atom-code (label h)) xs)
erase-success h empty p = refl
erase-success h (snoc xs x) p with position-bounded (arity (classifier h)) (length xs) p
... | j , pos , count with
    annotate-complete (domain (classifier h) j) xs
      (subst (length xs ≤_) (sym (domain-arity (classifier h) j ∙ count)) ≤-refl)
  | annotate-complete (family (classifier h) j) xs
      (subst (length xs ≤_) (sym (family-arity (classifier h) j ∙ cong suc count)) ≤-sucℕ)
  | annotate-complete h xs (≤-trans ≤-sucℕ p)
... | D , deq | E , eeq | f , feq =
  cong (λ at → S.map-maybe Raw.erase (choose at step)) pos ∙
  cong₂ (λ D E → S.map-maybe Raw.erase (join a b D E (annotate h xs) x)) deq eeq ∙
  cong (λ f → S.map-maybe Raw.erase (join a b (just D) (just E) f x)) feq ∙
  cong (λ t → just (I._·_ t (Raw.erase x)))
    (just-inj _ _ (cong (S.map-maybe Raw.erase) (sym feq)
      ∙ erase-success h xs (≤-trans ≤-sucℕ p)))
  where
  a = S.domain-rank (ranks (classifier h)) j
  b = S.suffix-rank (ranks (classifier h)) (tail-rank (classifier h)) (fsuc j)
  step = λ j → join
    (S.domain-rank (ranks (classifier h)) j)
    (S.suffix-rank (ranks (classifier h)) (tail-rank (classifier h)) (fsuc j))
    (annotate (domain (classifier h) j) xs) (annotate (family (classifier h) j) xs) (annotate h xs) x

annotated-erase : (h : Head) (xs : Arguments n) → length xs ≤ arity (classifier h)
  → Raw.erase (annotated h xs) ≡ spine (Raw.atom-code (label h)) xs
annotated-erase h xs p = just-inj _ _
  (cong (S.map-maybe Raw.erase) (sym (annotate-exact h xs p)) ∙ erase-success h xs p)
