{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryOriginalOperationComparison where

-- Comparison and TOTAL quotation of the six original typing rules. The
-- parameters are ordinary operation semantics and their scoped native
-- readout. Graph soundness and represented reflection are derived, never
-- supplied as hypotheses. This uses the held finite-equality source law.
open import PTSPrelude
import Cubical.HITs.PropositionalTruncation as PT
import StrongCombinatory as C
import NativeTyping as N
import CombinatoryOriginalGraph as G
import CombinatoryOriginalContexts as Context
import CombinatoryOriginalAlignment as Alignment
import CombinatoryOriginalTyping as Typing
import CombinatoryOriginalOperationReadout as Operations
import CombinatoryOriginalOperationSoundness as Soundness
import CombinatoryRealizationRawSoundness as Sound
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryRepresentationFrames as Frames
import CombinatoryRepresentationGraph as Representation
import CombinatoryReadoutValues as Reflected
import AnnotatedCombinatorySource as Annotated
private module S = Annotated.CatalogueSource

ValuesComparison : C.Con → Set
ValuesComparison Γ = ∀ {n} (ν : G.Environment n Γ) {t u : N.Term n}
  (v w : C.Tm Γ) → G.Graph ν t v → G.Graph ν u w → N.Beta t u → v ≡ w

module Interpret (operations : Operations.Operations) (readout : Sound.Readout)
  (scoped : Operations.Scoped operations readout) where
  module Meaning = Soundness.Interpret operations
  private module At = Meaning.Scoped readout scoped
  private module Reflection = Reflected.Interpret readout
  private module Separated = Alignment.Separated Meaning.universe-labels

  scoped-values : ∀ {n} (Ω : S.Context n) → ValuesComparison (S.world Ω)
  scoped-values Ω ν v w d e beta = Reflection.values Ω v w (At.related-at Ω ν d e beta)

  at-frame : ∀ {Γ} → Frames.Frame Γ → ValuesComparison Γ
  at-frame F = subst ValuesComparison (Frames.world-path F) (scoped-values (Frames.context F))

  compare-values : ∀ {Γ} → ValuesComparison Γ
  compare-values {Γ} ν v w d e beta = PT.rec (C.setTm v w)
    (λ F → at-frame F ν v w d e beta) (Representation.contexts Γ)

  compare-types : ∀ {n Γ} (ν : G.Environment n Γ) {A B : N.Term n}
    (D E : C.RankedTy Γ)
    → G.Graph ν A (Codes.code (snd D)) → G.Graph ν B (Codes.code (snd E))
    → N.Beta A B → D ≡ E
  compare-types ν D E d e beta = Separated.ranked-code-injective D E
    (compare-values ν (Codes.code (snd D)) (Codes.code (snd E)) d e beta)

  comparison : Typing.Comparison
  comparison {ν = ν} c D E {A} {B} = compare-types ν {A = A} {B = B} D E

  module Quote = Typing.Quote Meaning.universe-labels comparison
  open Quote public using (form; typing; context)
