{-# OPTIONS --cubical --safe --guardedness #-}
module NominalAdaptedCodes where

-- Ordinary code laws survive guard-independent decoding and reflexive
-- projection casts. This is transport of proved target laws, not a premise
-- about source typing or the intended classifier.
open import PTSPrelude
open import NominalModel using (Model)
open import NominalModelCodes using (CodeLaws)
open import NominalStructure using (code)
import NominalTotalDecoder as Decoder
import NominalReflexiveProjections as Projections
import NominalTotalApplication as Application

with-decoder : (m : Model) (d : Decoder.TotalDecoder m)
  → CodeLaws m → CodeLaws (Decoder.toModel m d)
with-decoder m d laws = record
  { universe-code = CodeLaws.universe-code laws
  ; Pi-code = CodeLaws.Pi-code laws
  ; q-code = CodeLaws.q-code laws
  ; weaken-code = CodeLaws.weaken-code laws
  ; weaken-body = CodeLaws.weaken-body laws
  ; lift-wk-code = CodeLaws.lift-wk-code laws
  ; return-q-code = CodeLaws.return-q-code laws
  ; El-code = λ {Γ} r t p → cong code (Decoder.TotalDecoder.agrees d {Γ} r t p)
      ∙ CodeLaws.El-code laws {Γ} r t p
  }

with-projections : (m : Model) → CodeLaws m → CodeLaws (Projections.Adapt.toModel m)
with-projections m = subst CodeLaws (sym (Projections.Adapt.agrees m))

adapt : (m : Model) (d : Decoder.TotalDecoder m) → CodeLaws m
  → CodeLaws (Projections.Adapt.toModel (Decoder.toModel m d))
adapt m d laws = with-projections (Decoder.toModel m d) (with-decoder m d laws)

-- Neither adapter changes the fields used by total application.
application : (m : Model) (d : Decoder.TotalDecoder m)
  → Application.TotalApplication m
  → Application.TotalApplication (Projections.Adapt.toModel (Decoder.toModel m d))
application m d op = record
  { apply = Application.TotalApplication.apply op
  ; apply-type = Application.TotalApplication.apply-type op
  ; apply-sound = Application.TotalApplication.apply-sound op
  }
