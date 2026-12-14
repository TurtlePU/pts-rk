{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryOriginalScopedSoundness where

-- Graph soundness in the actual finite source variable environment. Readout
-- variables need only compute by beta; they need not be judgmentally fresh.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J; substRefl)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import Cubical.HITs.PropositionalTruncation as PT
open import FiniteSyntax using (Fin)
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryOriginalGraph as G
import CombinatoryOriginalOperationReadout as Operations
import CombinatoryOriginalOperationSoundness as Soundness
import CombinatoryRealizationRawSoundness as Sound
import NativeTyping as N
import NativeAlgebra as Algebra
import NativeInversion as Inversion
open import NominalStructure using (body)
import BoundedReduction as Raw
private module S = Annotated.CatalogueSource

cast-replace : ∀ {k m n} (p : m ≡ n) (σ : Fin k → N.Term m) (t : N.Term k)
  → subst N.Term p (Raw.replace σ t) ≡ Raw.replace (λ i → subst N.Term p (σ i)) t
cast-replace {m = m} p σ t = J
  (λ n p → subst N.Term p (Raw.replace σ t) ≡ Raw.replace (λ i → subst N.Term p (σ i)) t)
  (substRefl {B = N.Term} (Raw.replace σ t)
    ∙ cong (λ ρ → Raw.replace ρ t) (funExt (λ i → sym (substRefl {B = N.Term} (σ i))))) p

module Interpret (operations : Operations.Operations) (readout : Sound.Readout)
  (scoped : Operations.Scoped operations readout) where
  private module O = Operations.Operations operations
  private module I = Sound.Readout readout
  private module At = Operations.Scoped scoped
  private module Meaning = Soundness.Interpret operations

  sound : ∀ {n m} (Ω : S.Context n) (ν : G.Environment m (S.world Ω)) {raw t}
    → G.Graph ν raw t → ∥ N.Beta (Raw.replace (λ i → I.subject Ω (ν i)) raw) (I.subject Ω t) ∥₁
  sound Ω ν {raw} {t} g =
    let γ = fst (At.environment Ω)
        w = snd (At.environment Ω)
        σ = λ i → body (O.term γ w (ν i))
        bridge = cong (λ ρ → Raw.replace ρ raw) (funExt (λ i → At.subject Ω (ν i)))
          ∙ sym (cast-replace (At.scope Ω) σ raw)
    in PT.map (λ e → N.beta-trans (Inversion.beta-path bridge)
      (N.beta-trans (Soundness.cast-beta (At.scope Ω) e) (Inversion.beta-path (sym (At.subject Ω t)))))
      (Meaning.sound γ w ν g)

  canonical : ∀ {n} (Ω : S.Context n) {raw t}
    → G.Graph (S.environment Ω) raw t → ∥ N.Beta raw (I.subject Ω t) ∥₁
  canonical Ω {raw} g = PT.map (N.beta-trans
    (N.beta-trans (Inversion.beta-path (sym (Algebra.replace-id raw)))
      (Algebra.beta-replace-images Raw.var (λ i → I.subject Ω (S.environment Ω i)) (I.free Ω) raw)))
    (sound Ω (S.environment Ω) g)
