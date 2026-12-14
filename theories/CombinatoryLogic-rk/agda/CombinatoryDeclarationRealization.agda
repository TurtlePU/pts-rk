{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDeclarationRealization where

-- Context declarations carry actual type-code subjects. Their reconstructed
-- weakened code realizes the exact classifier of every older variable.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import StrongCombinatory as C
import CatalogueStages as St
import AnnotatedCombinatorySource as A
import CombinatoryRealizationNaturality as N

module Declarations (Atom : Set) (closed : Atom → C.Tm C.empty) where
  module S = A.Source Atom closed
  module Natural = N.Natural Atom closed

  record Classifier {n : Nat} (Ω : S.Context n) (i : Fin n) : Set where
    field
      value : C.Tm (S.world Ω)
      realizes : S.Realizes Ω (snd (S.declaration Ω i)) value
      sorted : C.tyOf value ≡ (zero , C.U (fst (S.declaration Ω i)))
      classifies : C.tyOf (S.environment Ω i)
        ≡ (fst (S.declaration Ω i) , C.El (fst (S.declaration Ω i)) value sorted)
  open Classifier public

  classify : ∀ {n} (Ω : S.Context n) (i : Fin n) → Classifier Ω i
  classify S.empty ()
  classify (S.extend Ω a D D′ rd pd) i = St.fin-cases
    (λ i → Classifier (S.extend Ω a D D′ rd pd) i) i here there
    where
    domain = C.El a D′ pd
    W = C.wk domain
    pD′ : C.tyOf (C.subTm D′ W) ≡ (zero , C.U a)
    pD′ = C.El-sub-guard a D′ pd W
    here : Classifier (S.extend Ω a D D′ rd pd) fzero
    here = record
      { value = C.subTm D′ W
      ; realizes = Natural.weaken-realizes Ω a D D′ rd pd rd
      ; sorted = pD′
      ; classifies = λ j → a , C.El-sub-derived a D′ pd W j
      }
    there : (j : Fin _) → Classifier (S.extend Ω a D D′ rd pd) (fsuc j)
    there j = record
      { value = C.subTm (value previous) W
      ; realizes = Natural.weaken-realizes Ω a D D′ rd pd (realizes previous)
      ; sorted = C.El-sub-guard r (value previous) (sorted previous) W
      ; classifies = cong (λ X → C.subRanked X W) (classifies previous)
        ∙ λ k → r , C.El-sub-derived r (value previous) (sorted previous) W k
      }
      where
      previous = classify Ω j
      r = fst (S.declaration Ω j)

module Catalogue = Declarations A.CatalogueAtom A.catalogue-closed
