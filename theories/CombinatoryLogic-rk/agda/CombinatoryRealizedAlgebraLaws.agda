{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRealizedAlgebraLaws where

-- The exact code algebra realizes the already constructed quotient-valued
-- operations. Thus computational representations and proof histories do not
-- change their source meaning, and source substitution laws apply directly.
open import PTSPrelude
import Cubical.HITs.PropositionalTruncation as Trunc
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryRealizedAlgebra as R
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryQuotientAbstraction as Lambda
import CombinatoryAbstractionNaturality as Natural
import CombinatoryStrongRepresentation as Literal
import CombinatoryTransport as Transport
private module S = A.CatalogueSource

code : ∀ {n r} {Ω : S.Context n} {D : S.Code n} (A : R.Type Ω r D)
  → R.Type.value A ≡ Codes.code (R.decode A)
code A = sym (Codes.code-decoded (R.Type.value A) (R.Type.sorted A))

product : ∀ {n a b} {Ω : S.Context n} {D : S.Code n}
  (A : R.Type Ω a D) {body : S.Code (suc n)} (B : R.Type (R.extend A) b body)
  → R.Type.value (R.Product.product A B) ≡ Codes.code (C.Pi (R.decode A) (R.decode B))
product A B = code (R.Product.product A B) ∙ cong Codes.code (R.Product.decoded A B)

function : ∀ {n a b} {Ω : S.Context n} {D : S.Code n}
  (A : R.Type Ω a D) {body t : S.Code (suc n)} (B : R.Type (R.extend A) b body)
  (u : R.Term B t)
  → R.Term.value (R.Product.function A B u) ≡ Lambda.abstraction (R.decode A) (R.Term.value u)
function {Ω = Ω} {D} A B u = Trunc.rec
  (C.setTm (R.Term.value (R.Product.function A B u)) (Lambda.abstraction (R.decode A) (R.Term.value u)))
  (λ image → C.image-xi (Literal.InContext.literal Ω _ D (R.Type.value A) (R.Type.realizes A)
    (R.Type.sorted A) (R.Term.realizes u)) image refl)
  (Lambda.literal (R.decode A) (R.Term.value u))

code-substitution : ∀ {n r Δ} {Ω : S.Context n} {D : S.Code n}
  (A : R.Type Ω r D) (σ : C.Sub Δ (S.world Ω))
  → C.subTm (R.Type.value A) σ ≡ Codes.code (C.subTy (R.decode A) σ)
code-substitution A σ = cong (λ t → C.subTm t σ) (code A)
  ∙ sym (Codes.code-substitution (R.decode A) σ)

function-substitution : ∀ {n a b Δ} {Ω : S.Context n} {D : S.Code n}
  (A : R.Type Ω a D) {body t : S.Code (suc n)} (B : R.Type (R.extend A) b body)
  (u : R.Term B t) (σ : C.Sub Δ (S.world Ω))
  → C.subTm (R.Term.value (R.Product.function A B u)) σ
    ≡ Lambda.abstraction (C.subTy (R.decode A) σ) (C.subTm (R.Term.value u) (C.lift σ (R.decode A)))
function-substitution A B u σ = cong (λ t → C.subTm t σ) (function A B u)
  ∙ Natural.natural (R.decode A) (R.Term.value u) σ


-- These are the function/product rebuilding steps: recursive source paths
-- for the normalized domain and open body determine the rebuilt source
-- value, even when every annotated representation has changed.
product-congruence : ∀ {n a b} {Ω : S.Context n} {D D′ : S.Code n}
  (A : R.Type Ω a D) (A′ : R.Type Ω a D′)
  {body body′ : S.Code (suc n)} (B : R.Type (R.extend A) b body) (B′ : R.Type (R.extend A′) b body′)
  (p : R.decode A ≡ R.decode A′)
  → PathP (λ i → C.Ty (C.ext (S.world Ω) (p i)) b) (R.decode B) (R.decode B′)
  → R.Type.value (R.Product.product A B) ≡ R.Type.value (R.Product.product A′ B′)
product-congruence A A′ B B′ p q = product A B
  ∙ cong Codes.code (λ i → C.Pi (p i) (q i)) ∙ sym (product A′ B′)

function-congruence : ∀ {n a b c} {Ω : S.Context n} {D D′ : S.Code n}
  (A : R.Type Ω a D) (A′ : R.Type Ω a D′)
  {body body′ t t′ : S.Code (suc n)} (B : R.Type (R.extend A) b body) (B′ : R.Type (R.extend A′) c body′)
  (u : R.Term B t) (u′ : R.Term B′ t′) (p : R.decode A ≡ R.decode A′)
  → PathP (λ i → C.Tm (C.ext (S.world Ω) (p i))) (R.Term.value u) (R.Term.value u′)
  → R.Term.value (R.Product.function A B u) ≡ R.Term.value (R.Product.function A′ B′ u′)
function-congruence A A′ B B′ u u′ p q = function A B u
  ∙ (λ i → Lambda.abstraction (p i) (q i)) ∙ sym (function A′ B′ u′)


application-congruence : ∀ {n a b} {Ω : S.Context n} {D D′ : S.Code n}
  (A : R.Type Ω a D) (A′ : R.Type Ω a D′)
  {body body′ : S.Code (suc n)} (B : R.Type (R.extend A) b body) (B′ : R.Type (R.extend A′) b body′)
  {f f′ x x′ : S.Code n}
  (t : R.Term (R.Product.product A B) f) (t′ : R.Term (R.Product.product A′ B′) f′)
  (u : R.Term A x) (u′ : R.Term A′ x′)
  (p : R.decode A ≡ R.decode A′)
  → PathP (λ i → C.Ty (C.ext (S.world Ω) (p i)) b) (R.decode B) (R.decode B′)
  → R.Term.value t ≡ R.Term.value t′ → R.Term.value u ≡ R.Term.value u′
  → R.Term.value (R.Instantiate.application A B u t) ≡ R.Term.value (R.Instantiate.application A′ B′ u′ t′)
application-congruence A A′ B B′ t t′ u u′ p q f x = Transport.runAp-cong
  (R.Instantiate.Apply.application A B u t) (R.Instantiate.Apply.application A′ B′ u′ t′) f x
  (Transport.annotation-path refl (R.Instantiate.Apply.family-decoded A B u t)
    ∙ Transport.annotation-path p q
    ∙ sym (Transport.annotation-path refl (R.Instantiate.Apply.family-decoded A′ B′ u′ t′)))
