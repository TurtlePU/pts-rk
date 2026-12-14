{-# OPTIONS --cubical --safe --guardedness #-}
module NominalTelescopeEvaluation where

-- Ordinary finite exposure evaluation, before any source interpretation.
-- The tuple consists of the actual projections of the supplied substitution.
-- Literal readout, native head computation, and guarded applications are
-- independent inputs; the decoded residual type is derived from them.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT
import NominalModel as Interface
import NominalOperations as N
import NominalStructure as Structure
import NominalTotalDecoder as Decoder
import NominalTotalApplication as Total
import NominalReflexiveProjections as Projections
import NominalAdaptedCodes as AdaptedCodes
import NominalModelApplication as Application
import NominalModelCodes as Codes
import NominalReindexingCodes as Reindexing
import NominalStageTelescope as Telescope
import NominalTelescopeReadout as Readout
import NominalTelescopeInstantiation as Instantiation
import NominalTupleApplication as Tuples
import NominalFiniteDecoding as Decoding
import NativeCatalogueTelescope as NativeTelescope
import NormalizedNaturalModel as Context
import NormalizedSubstitution as Substitution
import NativeTyping as Native
import NativeInversion as Inversion
import CatalogueStages as St
import BoundedReduction as Raw

module Evaluation (model : Interface.Model) (decoder : Decoder.TotalDecoder model)
  (operation : Application.Application model) (laws : Codes.CodeLaws model)
  (images : Instantiation.ProjectionImages model) (action : Reindexing.Reindexing model) where
  open Interface.Model model using (tyOf; universe; subTy)

  exposed : ∀ {γ δ n r} {rs : St.Ranks n}
    (ts : Telescope.Telescope.Tel model δ rs)
    (D : N.Ty (Telescope.Telescope.end model ts) r)
    (raw : NativeTelescope.Telescope (Context.length (N.rawCon δ)) rs r)
    → Readout.Telescope.read model ts D ≡ raw
    → (e : Fin (suc n))
    → (σ : N.Sub γ (Telescope.Telescope.end model (Telescope.Telescope.prefix model ts e)))
    → (head out : N.Tm γ)
    → tyOf out ≡ (zero , universe (St.suffix-rank rs r e))
    → ∥ Native.Beta
        (Raw.replace
          (Substitution.sub-images (N.rawSub
            (Instantiation.Telescope.base-sub model images action (Telescope.Telescope.prefix model ts e) σ)))
          (NativeTelescope.exposed raw e)) (Structure.body head) ∥₁
    → Tuples.Chains.Chain model operation (St.index e) head
        (Instantiation.Telescope.arguments model images action (Telescope.Telescope.prefix model ts e) σ) out
    → Decoder.TotalDecoder.decode decoder (St.suffix-rank rs r e) out
        ≡ subTy (Readout.Telescope.remaining model ts D e) σ
  exposed {γ} {δ} {n} {r} {rs} ts D raw literal e σ head out valid start chain =
    Decoding.Laws.decode-beta model decoder operation laws (St.suffix-rank rs r e) out valid
      (subTy (Readout.Telescope.remaining model ts D e) σ)
      (PT.rec2 squash₁
        (λ initial residual → ∣ Native.beta-trans initial
          (Native.beta-trans (Inversion.beta-path
            (cong (λ v → NativeTelescope.remaining v e environment arguments) (sym literal))) residual) ∣₁)
        (Tuples.Chains.exposed-tuple model operation raw e environment head values out start chain)
        (Instantiation.Telescope.Residual.remaining-sound model images action laws ts D e σ))
    where
    environment = Substitution.sub-images (N.rawSub
      (Instantiation.Telescope.base-sub model images action (Telescope.Telescope.prefix model ts e) σ))
    values = Instantiation.Telescope.arguments model images action (Telescope.Telescope.prefix model ts e) σ
    arguments = λ i → Structure.body (values i)

-- The direct finite classifiers use this exact ordinary target. The adapter
-- preserves all computational data and supplies its laws from those of model.
module Adapted (model : Interface.Model) (decoder : Decoder.TotalDecoder model)
  (application : Total.TotalApplication model) (codes : Codes.CodeLaws model)
  (images : Instantiation.ProjectionImages model) (action : Reindexing.Reindexing model) where
  target : Interface.Model
  target = Projections.Adapt.toModel (Decoder.toModel model decoder)

  decoding : Decoder.TotalDecoder target
  decoding = record
    { decode = Decoder.TotalDecoder.decode decoder
    ; agrees = λ r t p → refl
    }

  applying : Total.TotalApplication target
  applying = AdaptedCodes.application model decoder application

  operation : Application.Application target
  operation = Total.asApplication applying

  laws : Codes.CodeLaws target
  laws = AdaptedCodes.adapt model decoder codes

  projections : Instantiation.ProjectionImages target
  projections = Instantiation.with-projections (Decoder.toModel model decoder)
    (Instantiation.with-decoder model decoder images)

  reindexing : Reindexing.Reindexing target
  reindexing = record
    { type-sound = Reindexing.Reindexing.type-sound action
    ; term-sound = Reindexing.Reindexing.term-sound action
    }

  -- Public theorem over precisely these target operations and projections.
  open Evaluation target decoding operation laws projections reindexing public

  decode-refl : {Γ : N.Con} (r : Nat) (t : N.Tm Γ)
    → Decoder.TotalDecoder.decode decoding r t ≡ Decoder.TotalDecoder.decode decoder r t
  decode-refl r t = refl

  apply-refl : {Γ : N.Con} (f x : N.Tm Γ)
    → Total.TotalApplication.apply applying f x ≡ Total.TotalApplication.apply application f x
  apply-refl f x = refl

  subTy-refl : {Γ Δ : N.Con} {r : Nat} (T : N.Ty Δ r) (σ : N.Sub Γ Δ)
    → Interface.Model.subTy target T σ ≡ Interface.Model.subTy model T σ
  subTy-refl T σ = refl
