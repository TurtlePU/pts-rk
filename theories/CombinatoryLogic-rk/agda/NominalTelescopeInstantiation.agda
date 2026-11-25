{-# OPTIONS --cubical --safe --guardedness #-}
module NominalTelescopeInstantiation where

-- Actual target substitution projections reconstruct the explicit tuple
-- environment. Reindexing then gives the original beta law for its tail.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (substRefl)
open import FiniteSyntax using (Fin; fzero; fsuc)
open import NominalModel using (Model)
open import NominalStructure using (body; code)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import Cubical.HITs.PropositionalTruncation as PT
import NominalStructure
import NominalOperations as N
import NominalStageTelescope as Tel
import NominalTelescopeReadout as Readout
import NominalModelCodes as Codes
import NominalReindexingCodes as Reindexing
import NominalTotalDecoder as Decoder
import NominalReflexiveProjections as Projections
import NominalIrrelevantPair as Pair
import NativeNominalModel as NativeModel
import NativeReindexingCodes as NativeAction
import NativeNominalCodes as NativeCodes
import NormalizedSubstitution as Sub
import NormalizedNaturalModel as Scope
import NativeCatalogueTelescope as Raw
import NativeTyping as Native
import NativeInversion as Inversion
import CatalogueStages as St
import BoundedReduction as R

ProjectionImages : Model → Set
ProjectionImages model = ∀ {Γ Δ r} {A : M.Ty Δ r} (σ : M.Sub Γ (M.ext Δ A))
  → Raw.plug (Sub.sub-images (N.rawSub (M.fstS {A = A} σ))) (body (M.sndS {A = A} σ))
      ≡ Sub.sub-images (N.rawSub σ)
  where module M = Model model

native-projections : ProjectionImages NativeModel.native
native-projections σ = funExt λ i → St.fin-cases
  (λ i → Raw.plug (Sub.sub-images (N.rawSub (M.fstS σ))) (body (M.sndS σ)) i
    ≡ Sub.sub-images (N.rawSub σ) i) i refl (λ j → refl)
  where module M = Model NativeModel.native

with-decoder : (model : Model) (decoder : Decoder.TotalDecoder model)
  → ProjectionImages model → ProjectionImages (Decoder.toModel model decoder)
with-decoder model decoder images = images

with-projections : (model : Model) → ProjectionImages model
  → ProjectionImages (Projections.Adapt.toModel model)
with-projections model images {Γ} {Δ} {r} {A} σ = images (subst (M.Sub Γ) refl σ)
  ∙ cong (λ τ → Sub.sub-images (N.rawSub τ)) (substRefl {B = M.Sub Γ} σ)
  where module M = Model model

with-pair : (model : Model) → ProjectionImages model → ProjectionImages (Pair.Adapt.toModel model)
with-pair model images = images

module Telescope (model : Model) (images : ProjectionImages model)
  (action : Reindexing.Reindexing model) where
  open NominalStructure.Structure model
  open Tel.Telescope model
  private module Read = Readout.Telescope model

  base-sub : ∀ {Γ Δ n} {rs : St.Ranks n} (ts : Tel Δ rs) → Sub Γ (end ts) → Sub Γ Δ
  base-sub done σ = σ
  base-sub (step A ts) σ = fstS (base-sub ts σ)

  arguments : ∀ {Γ Δ n} {rs : St.Ranks n} (ts : Tel Δ rs) (σ : Sub Γ (end ts)) → Fin n → Tm Γ
  arguments done σ ()
  arguments (step A ts) σ i = St.fin-cases (λ _ → Tm _) i (sndS (base-sub ts σ)) (arguments ts σ)

  abstract
    tail-images : ∀ {Γ Δ n r} {rs : St.Ranks n} (ts : Tel Δ rs) (D : Ty (end ts) r) (σ : Sub Γ (end ts))
      → Readout.instantiate-tail (Read.read ts D) (Sub.sub-images (N.rawSub (base-sub ts σ)))
          (λ i → body (arguments ts σ i)) ≡ R.replace (Sub.sub-images (N.rawSub σ)) (code D)
    tail-images done D σ = refl
    tail-images (step A ts) D σ = cong (λ ρ → Readout.instantiate-tail (Read.read ts D) ρ
      (λ i → body (arguments ts σ i))) (images (base-sub ts σ)) ∙ tail-images ts D σ

    tail-sound : ∀ {Γ Δ n r} {rs : St.Ranks n} (ts : Tel Δ rs) (D : Ty (end ts) r) (σ : Sub Γ (end ts))
      → ∥ Native.Beta (Readout.instantiate-tail (Read.read ts D) (Sub.sub-images (N.rawSub (base-sub ts σ)))
          (λ i → body (arguments ts σ i))) (code (subTy D σ)) ∥₁
    tail-sound ts D σ = PT.map (Native.beta-trans (Inversion.beta-path (tail-images ts D σ)))
      (Reindexing.Reindexing.type-sound action D σ)

  module Residual (laws : Codes.CodeLaws model) where
    private module Reads = Read.Agreement laws
    abstract
      remaining-sound : ∀ {Γ Δ n r} {rs : St.Ranks n} (ts : Tel Δ rs) (D : Ty (end ts) r)
        (e : Fin (suc n)) (σ : Sub Γ (end (prefix ts e)))
        → ∥ Native.Beta (Raw.remaining (Read.read ts D) e
            (Sub.sub-images (N.rawSub (base-sub (prefix ts e) σ)))
            (λ i → body (arguments (prefix ts e) σ i)))
            (code (subTy (Read.remaining ts D e) σ)) ∥₁
      remaining-sound {Γ = Γ} {Δ} ts D e σ = PT.map (Native.beta-trans (Inversion.beta-path (sym literal)))
        (tail-sound (prefix ts e) (Read.remaining ts D e) σ)
        where
        environment : Fin (Scope.length (N.rawCon Δ)) → R.Raw Nat (Scope.length (N.rawCon Γ))
        environment = Sub.sub-images (N.rawSub (base-sub (prefix ts e) σ))
        tuple : Fin (St.index e) → R.Raw Nat (Scope.length (N.rawCon Γ))
        tuple = λ i → body (arguments (prefix ts e) σ i)
        literal : Readout.instantiate-tail (Read.read (prefix ts e) (Read.remaining ts D e)) environment tuple
          ≡ Raw.remaining (Read.read ts D) e environment tuple
        literal = cong (λ v → Readout.instantiate-tail v environment tuple) (Reads.remaining-code ts D e)
          ∙ Readout.remaining-as-tail (Read.read ts D) e environment tuple

-- All projection, reindexing and classifier-code laws have actual original
-- native instances; no source interpretation is used by this specialization.
module Original = Telescope NativeModel.native native-projections NativeAction.native
module OriginalResidual = Original.Residual NativeCodes.native
