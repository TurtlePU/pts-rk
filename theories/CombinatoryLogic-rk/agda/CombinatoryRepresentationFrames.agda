{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRepresentationFrames where

-- Context-relative source representations retain an actual enriched context
-- and its world path. Totality will assert only propositional existence of
-- such frames, never a choice of their underlying source trees.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J; substRefl; isProp)
import Cubical.HITs.PropositionalTruncation as Trunc
open Trunc using (∥_∥₁; ∣_∣₁; squash₁)
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryTypeCodes as Types
import CombinatoryRepresentationExistence as Exists
private module S = A.CatalogueSource

pull-type : ∀ {Γ Δ r} → Γ ≡ Δ → C.Ty Δ r → C.Ty Γ r
pull-type {r = r} p A = subst (λ Γ → C.Ty Γ r) (sym p) A

pull-term : ∀ {Γ Δ} → Γ ≡ Δ → C.Tm Δ → C.Tm Γ
pull-term p t = subst C.Tm (sym p) t

record Frame (Γ : C.Con) : Set where
  constructor frame
  field
    length : Nat
    context : S.Context length
    world-path : S.world context ≡ Γ
open Frame public

TyGraph : ∀ {Γ r} → C.Ty Γ r → Frame Γ → Set
TyGraph A F = Exists.Encoded (context F) (pull-type (world-path F) A)

TmGraph : ∀ {Γ} → C.Tm Γ → Frame Γ → Set
TmGraph t F = Exists.Coded (context F) (pull-term (world-path F) t)

ty-graph-prop : ∀ {Γ r} {A : C.Ty Γ r} {F : Frame Γ} → isProp (TyGraph A F)
ty-graph-prop = Exists.encoded-prop

tm-graph-prop : ∀ {Γ} {t : C.Tm Γ} {F : Frame Γ} → isProp (TmGraph t F)
tm-graph-prop = squash₁

empty : Frame C.empty
empty = frame zero S.empty refl

extension-pull : ∀ {Γ Δ r} (p : Γ ≡ Δ) (A : C.Ty Δ r)
  → C.ext Γ (pull-type p A) ≡ C.ext Δ A
extension-pull {Γ = Γ} {r = r} p = J
  (λ Δ p → (A : C.Ty Δ r) → C.ext Γ (pull-type p A) ≡ C.ext Δ A)
  (λ A → cong (C.ext Γ) (substRefl {B = λ Γ → C.Ty Γ r} A)) p

extend : ∀ {Γ r} (F : Frame Γ) (A : C.Ty Γ r)
  → TyGraph A F → ∥ Frame (C.ext Γ A) ∥₁
extend {r = r} F A (Types.encoded t pt et , coded) = Trunc.rec squash₁ make coded
  where
  make : Σ (S.Code (length F)) (λ code → S.Realizes (context F) code t)
    → ∥ Frame (C.ext _ A) ∥₁
  make (code , rt) = ∣ frame (suc (length F)) (S.extend (context F) r code t rt pt)
    (cong (C.ext (S.world (context F))) et ∙ extension-pull (world-path F) A) ∣₁
