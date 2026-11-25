{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryEncodedProduct where

-- A dependent product encoding from represented domain/body encodings.
-- The body tree is existential; uniqueness permits propositional elimination.
open import PTSPrelude
import Cubical.HITs.PropositionalTruncation as Trunc
open Trunc using (∣_∣₁)
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryTypeCodes as Types
import CombinatoryRepresentationExistence as Exists
import CombinatoryProductCorrectness as Product
import CombinatoryCanonicalAtoms as Programs
private module S = A.CatalogueSource

module Over {n : Nat} (Ω : S.Context n) (a b : Nat)
  (D : S.Code n) (D′ : C.Tm (S.world Ω)) (rd : S.Realizes Ω D D′)
  (pd : C.tyOf D′ ≡ (zero , C.U a)) where
  domain = C.El a D′ pd
  extended = S.extend Ω a D D′ rd pd

  product : {B : C.Ty (C.ext (S.world Ω) domain) b}
    → Exists.Encoded extended B → Exists.Encoded Ω (C.Pi domain B)
  product {B} (Types.encoded body′ pb eb , coded) =
    Trunc.rec Exists.encoded-prop make coded
    where
    make : Σ (S.Code (suc n)) (λ body → S.Realizes extended body body′)
      → Exists.Encoded Ω (C.Pi domain B)
    make (body , rb) =
      (Types.encoded Output.value Output.sorted (Output.decoded ∙ cong (C.Pi domain) eb)) ,
      ∣ Programs.product (S.declaration Ω) a b D body , Output.realizes ∣₁
      where module Output = Product.Product Ω a b D D′ rd pd body body′ rb pb
