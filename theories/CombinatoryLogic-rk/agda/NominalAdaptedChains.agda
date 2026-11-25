{-# OPTIONS --cubical --safe --guardedness #-}
module NominalAdaptedChains where

open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import NominalModel as Interface
import NominalTotalDecoder as Decoder
import NominalTotalApplication as Application
import NominalReflexiveProjections as Projections
import NominalAdaptedCodes as AdaptedCodes
import NominalTupleApplication as Tuples

-- Application chains mention only the unchanged type and application fields.
-- Recursing on their finite length avoids transporting unrelated projections.
module Adapt (model : Interface.Model) (decoder : Decoder.TotalDecoder model)
  (application : Application.TotalApplication model) where
  private
    module M = Interface.Model model
    target = Projections.Adapt.toModel (Decoder.toModel model decoder)
    operation = Application.asApplication application
    adapted = Application.asApplication (AdaptedCodes.application model decoder application)
    module Source = Tuples.Chains model operation
    module Target = Tuples.Chains target adapted

  chain : {Γ : M.Con} (n : Nat) (f : M.Tm Γ) (xs : Fin n → M.Tm Γ) (out : M.Tm Γ)
    → Source.Chain n f xs out → Target.Chain n f xs out
  chain zero f xs out p = p
  chain (suc n) f xs out (a , b , A , B , pf , px , rest) =
    a , b , A , B , pf , px ,
    chain n (Application.TotalApplication.apply application f (xs fzero))
      (λ i → xs (fsuc i)) out rest
