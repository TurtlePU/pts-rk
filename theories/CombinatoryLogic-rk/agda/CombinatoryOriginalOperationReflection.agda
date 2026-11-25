{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryOriginalOperationReflection where

-- Source paths reflect to ORIGINAL beta on graph inputs in an actual
-- constructor-aligned context. The empty interpretation is an ordinary
-- point law; no reflection/faithfulness theorem is supplied as a field.
open import PTSPrelude
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT
import StrongCombinatory as C
import CombinatoryOriginalOperationReadout as Operations
import CombinatoryOriginalOperationSoundness as Soundness
import CombinatoryOriginalEnvironment as ContextMeaning
import CombinatoryOriginalGraph as G
import CombinatoryOriginalContexts as Context
import NominalOperations as Nominal
import NativeTyping as N
import NativeInversion as Inversion

module Interpret (operations : Operations.Operations)
  (empty-image : Operations.Operations.Relation operations C.empty Nominal.ε) where
  private module O = Operations.Operations operations
  private module Meaning = Soundness.Interpret operations
  module Environment = ContextMeaning.Interpret O.Relation O.type O.term empty-image O.extended O.newest O.weakening

  sound : ∀ {n Γ} {Ξ : N.Context n} {ν : G.Environment n Γ}
    (c : Context.Context Ξ Γ ν) {raw t} → G.Graph ν raw t
    → ∥ N.Beta raw (Environment.subject c t) ∥₁
  sound {ν = ν} c {raw} g = PT.map
    (λ e → N.beta-trans (Inversion.beta-path (sym (Environment.replacement c raw)))
      (Soundness.cast-beta (Environment.scope c) e))
    (Meaning.sound (fst (Environment.environment c)) (snd (Environment.environment c)) ν g)

  equality : ∀ {n Γ} {Ξ : N.Context n} {ν : G.Environment n Γ}
    (c : Context.Context Ξ Γ ν) {raw raw′ t u}
    → G.Graph ν raw t → G.Graph ν raw′ u → t ≡ u → ∥ N.Beta raw raw′ ∥₁
  equality c p q e = PT.rec2 squash₁
    (λ left right → ∣ N.beta-trans left (N.beta-trans
      (Inversion.beta-path (cong (Environment.subject c) e)) (N.beta-sym right)) ∣₁)
    (sound c p) (sound c q)
