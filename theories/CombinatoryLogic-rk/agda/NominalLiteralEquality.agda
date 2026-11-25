{-# OPTIONS --cubical --safe --guardedness #-}
module NominalLiteralEquality where

-- The target equation for the added source quotient law. Representation
-- soundness is supplied separately by the actual fold's recursive Rep proof.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import NominalStructure using (body)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as Trunc
import CombinatoryAnnotatedCode as A
import CombinatoryLiteralPatterns as P
import CombinatoryLiteralEquality as E
import CombinatoryLiteralPatternInterpretation as Embed
import CombinatoryLiteralEqualityInterpretation as Interpretation
import CombinatoryRawBracket as Raw
import DependentBracketImages as I
import NativeTyping as Native
import NativeAlgebra as Algebra
import BoundedReduction as R
import NominalOperations as N
import NominalContextEquality as Equality
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

expanded : {t u : T.Code n} → E._≈_ (P.erase t) (P.erase u)
  → Native.Beta (I.expand (Raw.erase t)) (I.expand (Raw.erase u))
expanded {t = t} {u} e = subst (λ endpoints → Native.Beta (fst endpoints) (snd endpoints))
  (λ i → I.expand (Embed.erase t i) , I.expand (Embed.erase u i)) (Interpretation.sound e)

under-environment : (ν : Fin n → Native.Term m) {t u : T.Code n}
  → E._≈_ (P.erase t) (P.erase u)
  → Native.Beta (R.replace ν (I.expand (Raw.erase t))) (R.replace ν (I.expand (Raw.erase u)))
under-environment ν e = Algebra.beta-replace ν (expanded e)

abstract
  equation : {Γ : N.Con} (ν : Fin n → N.Tm Γ) (A B : T.Code n) (t u : N.Tm Γ)
    → E._≈_ (P.erase A) (P.erase B)
    → ∥ Native.Beta (R.replace (λ i → body (ν i)) (I.expand (Raw.erase A))) (body t) ∥₁
    → ∥ Native.Beta (R.replace (λ i → body (ν i)) (I.expand (Raw.erase B))) (body u) ∥₁
    → t ≡ u
  equation ν A B t u e rt ru = Equality.term-beta t u
    (Trunc.rec2 squash₁ (λ p q → ∣ Native.beta-trans (Native.beta-sym p)
      (Native.beta-trans (under-environment (λ i → body (ν i)) e) q) ∣₁) rt ru)
