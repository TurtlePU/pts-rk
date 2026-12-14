{-# OPTIONS --cubical --safe --guardedness #-}
module NominalIrrelevantPairAdapters where

open import PTSPrelude
open import NominalModel using (Model)
open import NominalModelCodes using (CodeLaws)
import NominalIrrelevantPair as Pair
import NominalTotalDecoder as Decoder
import NominalTotalApplication as Application

module Adapt (m : Model) where
  private module M = Model m
  private module P = Pair.Adapt m

  codes : CodeLaws m → CodeLaws P.toModel
  codes = subst CodeLaws (sym P.agrees)

  decoder : Decoder.TotalDecoder m → Decoder.TotalDecoder P.toModel
  decoder d = record
    { decode = Decoder.TotalDecoder.decode d
    ; agrees = Decoder.TotalDecoder.agrees d
    }

  application : Application.TotalApplication m → Application.TotalApplication P.toModel
  application op = record
    { apply = Application.TotalApplication.apply op
    ; apply-type = λ {Γ} {a} {b} D E f x pf px →
        Application.TotalApplication.apply-type op {Γ} {a} {b} D E f x pf px
        ∙ (λ i → b , M.subTy E (sym (P.pair-agrees {Γ} {Γ} {a} {D} M.id x px) i))
    ; apply-sound = Application.TotalApplication.apply-sound op
    }

  application-data : (op : Application.TotalApplication m) {Γ : M.Con} (f x : M.Tm Γ)
    → Application.TotalApplication.apply (application op) f x
      ≡ Application.TotalApplication.apply op f x
  application-data op f x = refl
