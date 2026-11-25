{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryOriginalOperationSoundness where

-- Structural original-graph soundness is derived from operation semantics.
-- The interpretation parameter contains no graph or adequacy theorem.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J; substRefl; subst2)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import StrongCombinatory as C
import CombinatoryOriginalGraph as G
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryOriginalOperationReadout as Readout
import CombinatoryRealizationRawSoundness as Sound
import AnnotatedCombinatorySource as Annotated
import NominalOperations as N
open import NominalStructure using (body; code)
import NativeTyping as T
import NativeAlgebra as Algebra
import NativeInversion as Inversion
import NativeConfluence as Confluence
import BoundedReduction as Raw
private module S = Annotated.CatalogueSource

cast-beta : {m n : Nat} (p : m ≡ n) {t u : T.Term m}
  → T.Beta t u → T.Beta (subst T.Term p t) (subst T.Term p u)
cast-beta {m} p = J (λ n p → {t u : T.Term m}
  → T.Beta t u → T.Beta (subst T.Term p t) (subst T.Term p u))
  (λ {t} {u} h → subst2 T.Beta (sym (substRefl {B = T.Term} t))
    (sym (substRefl {B = T.Term} u)) h) p

module Interpret (operations : Readout.Operations) where
  private module O = Readout.Operations operations

  environment-extension : ∀ {n Γ a} (γ : N.Con) (w : O.Relation Γ γ)
    (ν : G.Environment n Γ) (A : C.Ty Γ a)
    → (λ i → body (O.term (N.ext γ (O.type γ w A)) (O.extended γ w A) (C.extendEnv ν A i)))
      ≡ Raw.liftSubstitution (λ i → body (O.term γ w (ν i)))
  environment-extension γ w ν A = funExt λ i → St.fin-cases
    (λ i → body (O.term (N.ext γ (O.type γ w A)) (O.extended γ w A) (C.extendEnv ν A i))
      ≡ Raw.liftSubstitution (λ j → body (O.term γ w (ν j))) i)
    i (O.newest γ w A) (λ j → O.weakening γ w A (ν j))

  sound : ∀ {n Γ} (γ : N.Con) (w : O.Relation Γ γ)
    (ν : G.Environment n Γ) {raw t} → G.Graph ν raw t
    → ∥ T.Beta (Raw.replace (λ i → body (O.term γ w (ν i))) raw) (body (O.term γ w t)) ∥₁
  sound γ w ν (G.universe i) = ∣ Inversion.beta-path (sym (O.universe γ w i)) ∣₁
  sound γ w ν (G.variable-term i) = ∣ T.beta-refl ∣₁
  sound γ w ν (G.product {A = A} {B = B} D E d e) =
    let ξ = N.ext γ (O.type γ w D)
        z = O.extended γ w D
        domain = PT.map (λ p → T.beta-trans p (Inversion.beta-path (O.type-code γ w D)))
          (sound γ w ν d)
        family = PT.map (λ p → T.beta-trans
          (Inversion.beta-path (cong (λ ρ → Raw.replace ρ B) (sym (environment-extension γ w ν D))))
          (T.beta-trans p (Inversion.beta-path (O.type-code ξ z E))))
          (sound ξ z (C.extendEnv ν D) e)
    in PT.rec2 squash₁ (λ hd he → ∣ T.beta-trans (Algebra.beta-pi hd he)
      (Inversion.beta-path (sym (O.type-code γ w (C.Pi D E) ∙ O.product γ w D E))) ∣₁) domain family
  sound γ w ν (G.abstraction {A = A} {b = b} D t d e) =
    let ξ = N.ext γ (O.type γ w D)
        z = O.extended γ w D
        domain = PT.map (λ p → T.beta-trans p (Inversion.beta-path (O.type-code γ w D)))
          (sound γ w ν d)
        body-proof = PT.map (λ p → T.beta-trans
          (Inversion.beta-path (cong (λ ρ → Raw.replace ρ b) (sym (environment-extension γ w ν D)))) p)
          (sound ξ z (C.extendEnv ν D) e)
    in PT.rec2 squash₁ (λ hd hb → PT.map (T.beta-trans (Algebra.beta-lam hd hb))
      (O.abstraction γ w D t)) domain body-proof
  sound γ w ν (G.application d f x) = PT.rec2 squash₁
    (λ pf px → PT.map (T.beta-trans (Algebra.beta-app pf px)) (O.application γ w d))
    (sound γ w ν f) (sound γ w ν x)

  related : ∀ {n Γ} (γ : N.Con) (w : O.Relation Γ γ)
    (ν : G.Environment n Γ) {raw raw′ t u}
    → G.Graph ν raw t → G.Graph ν raw′ u → T.Beta raw raw′
    → ∥ T.Beta (body (O.term γ w t)) (body (O.term γ w u)) ∥₁
  related γ w ν p q eq = PT.rec2 squash₁
    (λ left right → ∣ T.beta-trans (T.beta-sym left)
      (T.beta-trans (Algebra.beta-replace (λ i → body (O.term γ w (ν i))) eq) right) ∣₁)
    (sound γ w ν p) (sound γ w ν q)

  universe-labels : ∀ {Γ a b} → _≡_ {A = C.Ty Γ zero} (C.U a) (C.U b) → a ≡ b
  universe-labels {Γ} {a} {b} p =
    let γ = fst (O.chosen Γ)
        w = snd (O.chosen Γ)
    in Confluence.sort-injective (Inversion.beta-path
      (sym (O.type-universe γ w a) ∙ cong code (cong (O.type γ w) p) ∙ O.type-universe γ w b))

  module Scoped (readout : Sound.Readout) (scoped : Readout.Scoped operations readout) where
    private module I = Sound.Readout readout
    private module At = Readout.Scoped scoped

    related-at : ∀ {n m} (Ω : S.Context n) (ν : G.Environment m (S.world Ω)) {raw raw′ t u}
      → G.Graph ν raw t → G.Graph ν raw′ u → T.Beta raw raw′
      → ∥ T.Beta (I.subject Ω t) (I.subject Ω u) ∥₁
    related-at Ω ν {t = t} {u} p q e = PT.map
      (λ h → T.beta-trans (Inversion.beta-path (At.subject Ω t))
        (T.beta-trans (cast-beta (At.scope Ω) h) (Inversion.beta-path (sym (At.subject Ω u)))))
      (related (fst (At.environment Ω)) (snd (At.environment Ω)) ν p q e)
