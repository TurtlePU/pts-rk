{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryGeneratedExamples where

open import PTSPrelude
open import CombinatoryGeneratedNormal
import CombinatoryNormalDeduction as G
import CombinatoryNormalContextData as Data
import CombinatoryAnnotatedCode as A
private module T = A.Syntax A.CatalogueAtom
private variable n r : Nat

context-history : (Γ : Data.Telescope n) .(p q : G.Good Γ) → context Γ p ≡ context Γ q
context-history Γ p q = refl
type-history : (Γ : Con n) (A : T.Code n) .(p q : G.Form (Con.telescope Γ) r A)
  → normal-type {Γ = Γ} A p ≡ normal-type A q
type-history Γ A p q = refl
term-history : {Γ : Con n} (A : Ty Γ r) (t : T.Code n) .(p q : G.Has (Con.telescope Γ) r (Ty.code A) t)
  → normal-term {A = A} t p ≡ normal-term t q
term-history A t p q = refl

D = universe empty zero
B = weaken-type empty D D
identity = function empty D (newest empty D)
argument = as-term (universe empty 3)

-- This uses only independent generated constructors. Both the subject and
-- instantiated type compute to the argument, despite different derivations.
whole-beta : value zero (instantiate empty D B argument) (application empty D B identity argument)
  ≡ value zero D argument
whole-beta = refl
