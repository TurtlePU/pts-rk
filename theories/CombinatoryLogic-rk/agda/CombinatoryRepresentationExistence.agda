{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRepresentationExistence where

-- Propositional existence suffices for quotient-valued operations: type codes
-- and literal abstraction values are unique. No raw tree is selected.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (isProp; isProp→PathP)
open import Cubical.Foundations.HLevels using (isPropΣ)
import Cubical.HITs.PropositionalTruncation as Trunc
open Trunc using (∥_∥₁; ∣_∣₁; squash₁)
import StrongCombinatory as C
import CombinatoryTypeCodes as Types
import AnnotatedCombinatorySource as A
import CombinatoryStrongRepresentation as Representation
import CombinatoryBracketCorrectness as Bracket
private module S = A.CatalogueSource

-- Fixed-rank code reflection supplies equality of actual code subjects;
-- proof irrelevance then supplies equality of their guards and decodings.
type-code-prop : ∀ {Γ r} {D : C.Ty Γ r} → isProp (Types.TypeCode D)
type-code-prop {r = r} {D} (Types.encoded t pt et) (Types.encoded u pu eu) i =
  Types.encoded (e i) (p i) (d i)
  where
  e : t ≡ u
  e = C.code-reflect r t u pt pu (et ∙ sym eu)
  p : PathP (λ i → C.tyOf (e i) ≡ (zero , C.U r)) pt pu
  p = isProp→PathP (λ i → C.rankedSet (C.tyOf (e i)) (zero , C.U r)) pt pu
  d : PathP (λ i → C.El r (e i) (p i) ≡ D) et eu
  d = isProp→PathP (λ i → C.setTy (C.El r (e i) (p i)) D) et eu

Coded : ∀ {n} (Ω : S.Context n) → C.Tm (S.world Ω) → Set
Coded Ω t = ∥ Σ (S.Code _) (λ code → S.Realizes Ω code t) ∥₁

Encoded : ∀ {n r} (Ω : S.Context n) → C.Ty (S.world Ω) r → Set
Encoded Ω D = Σ (Types.TypeCode D) (λ q → Coded Ω (Types.term q))

encoded-prop : ∀ {n r} {Ω : S.Context n} {D : C.Ty (S.world Ω) r}
  → isProp (Encoded Ω D)
encoded-prop = isPropΣ type-code-prop (λ _ → squash₁)

encoded-from-existence : ∀ {n r} {Ω : S.Context n} {D : C.Ty (S.world Ω) r}
  → ∥ Encoded Ω D ∥₁ → Encoded Ω D
encoded-from-existence = Trunc.rec encoded-prop (λ q → q)

universe : ∀ {n} (Ω : S.Context n) (r : Nat) → Encoded Ω (C.U r)
universe Ω r = Types.universe-code r , ∣ S.universe r , S.universe-code r ∣₁

decode : ∀ {n r} {Ω : S.Context n} (t : C.Tm (S.world Ω))
  (p : C.tyOf t ≡ (zero , C.U r)) → Coded Ω t → Encoded Ω (C.El r t p)
decode t p coded = Types.decoded-code t p , coded

AbstractValue : ∀ {Γ a} (D : C.Ty Γ a) → C.Tm (C.ext Γ D) → Set
AbstractValue {Γ} D b = Σ (C.Tm Γ) (λ f → ∥ C.LiteralImage D f b ∥₁)

abstract-value-prop : ∀ {Γ a} {D : C.Ty Γ a} {b : C.Tm (C.ext Γ D)}
  → isProp (AbstractValue D b)
abstract-value-prop {D = D} {b} (f , im) (g , jm) i = e i , p i
  where
  e : f ≡ g
  e = Trunc.rec2 (C.setTm f g) (λ image image′ → C.image-xi image image′ refl) im jm
  p : PathP (λ i → ∥ C.LiteralImage D (e i) b ∥₁) im jm
  p = isProp→PathP (λ _ → squash₁) im jm

abstract-from-existence : ∀ {Γ a} {D : C.Ty Γ a} {b : C.Tm (C.ext Γ D)}
  → ∥ Σ (C.Tm Γ) (λ f → C.LiteralImage D f b) ∥₁ → AbstractValue D b
abstract-from-existence = Trunc.rec abstract-value-prop (λ (f , im) → f , ∣ im ∣₁)

module InContext {n : Nat} (Ω : S.Context n) (a : Nat)
  (D : S.Code n) (D′ : C.Tm (S.world Ω)) (rd : S.Realizes Ω D D′)
  (pd : C.tyOf D′ ≡ (zero , C.U a)) where
  module Compile = Bracket.InContext Ω a D D′ rd pd
  module Literal = Representation.InContext Ω a D D′ rd pd

  abstraction : {b : C.Tm (C.ext (S.world Ω) Compile.domain)}
    → Coded Compile.extended b → AbstractValue Compile.domain b
  abstraction = Trunc.rec abstract-value-prop
    (λ (t , rt) → Compile.Result.value (Compile.compile rt) , ∣ Literal.literal rt ∣₁)

-- All source type paths transport an existing represented encoding while
-- retaining its actual code subject and its represented tree existence.
convert : ∀ {n r} {Ω : S.Context n} {D E : C.Ty (S.world Ω) r}
  → D ≡ E → Encoded Ω D → Encoded Ω E
convert p (q , coded) = Types.transport-code p q , coded
