{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryReadoutValues where

-- Arbitrary source values have represented trees. Eliminate that existence
-- only into source equality, then apply checked represented reflection.
-- This uses the held finite-equality quotient and an ordinary native Readout.
open import PTSPrelude
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import Cubical.HITs.PropositionalTruncation as PT
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryChurchSource as Carrier
import CombinatoryRealizationRawSoundness as Sound
import CombinatoryRepresentedReadout as Reflected
import NativeTyping as Native
private module S = Annotated.CatalogueSource

module Interpret (readout : Sound.Readout) where
  private
    module I = Sound.Readout readout
    module Raw = Sound.Interpret readout
    module Reflection = Reflected.Interpret readout

  values : ∀ {n} (Ω : S.Context n) (v w : C.Tm (S.world Ω))
    → ∥ Native.Beta (I.subject Ω v) (I.subject Ω w) ∥₁ → v ≡ w
  values Ω v w beta = PT.rec3 (C.setTm v w)
    (λ (t , rt) (u , ru) e → Reflection.reflected rt ru
      (Native.beta-trans (Raw.Result.agrees (Raw.realize rt))
        (Native.beta-trans e (Native.beta-sym (Raw.Result.agrees (Raw.realize ru))))))
    (Carrier.represented Ω v) (Carrier.represented Ω w) beta
