{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchIntrinsicContextEquality where

-- Genuine context quotient paths, including differently scoped presented
-- representatives, yield actual native equality-certificate inhabitants.
-- This uses the same135-method family as Ty/Tm/Sub equality and formation.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J; substRefl)
open import Cubical.Data.Unit using (Unit)
import StrongCombinatory as Q
import AnnotatedCombinatorySource as A
import CombinatoryIntrinsicSource as Source
import CombinatoryIntrinsicContextSource as Transfer
import CombinatorySourceContextAlignment as Shape
import CombinatoryIntrinsicRuleProofs as Forms
import CombinatoryIntrinsicEqualityProofs as Proof
import CombinatoryIntrinsicEqualityRules as Rules
import CombinatoryDataTree as Data
import NativeChurchIntrinsicEquality as Native
import ChurchRuleSyntax as Rule
import CombinatoryRealizationRawSoundness as Sound
import NativeTyping as N
private module S = A.CatalogueSource

index : ∀ {n} → S.Context n → Data.Tree
index Ω = Forms.context (Source.context Ω)
cast-index : ∀ {n m} (p : n ≡ m) (Ω : S.Context n) → index (subst S.Context p Ω) ≡ index Ω
cast-index {n} p Ω = J (λ m p → index (subst S.Context p Ω) ≡ index Ω)
  (cong index (substRefl {B = S.Context} Ω)) p

module Interpret (readout : Sound.Readout)
  (extend-point : ∀ {n} (Ω : S.Context n) (r : Nat) (D : S.Code n) (v : Q.Tm (S.world Ω))
    (rd : S.Realizes Ω D v) (p : Q.tyOf v ≡ (zero , Q.U r))
    → Sound.Readout.context readout (S.extend Ω r D v rd p)
      ≡ N.extend (Sound.Readout.context readout Ω) (Sound.Readout.subject readout Ω v)) where
  private module Forward = Transfer.Interpret readout extend-point

  data Equation : Set where
    contexts : ∀ {n m} (Ω : S.Context n) (Ψ : S.Context m) → S.world Ω ≡ S.world Ψ → Equation

  conclusion : Equation → Data.Tree
  conclusion (contexts Ω Ψ p) = Proof.context (index Ω) (index Ψ)

  certificate : (e : Equation) → Rule.Derivation Rules.rules (conclusion e)
  certificate (contexts Ω Ψ p) = subst (λ t → Rule.Derivation Rules.rules (Proof.context t (index Ψ)))
    (cast-index (Shape.length Ω Ψ p) Ω) (Proof.context-proof (Forward.scoped Ω Ψ p))

  module Realization = Native.Church.Certificates Equation conclusion (λ _ → Unit) (λ e _ → certificate e)
  open Realization public
