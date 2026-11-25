{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryStrongAnnotations where

-- Every independent source derivation supplies all four original raw
-- annotation guards required by the proved binder-free normalizer.
open import PTSPrelude
import CombinatoryStrongDeduction as Source
import CombinatoryStrongDeductionSound as Sound
import CombinatoryNativeAnnotations as Annotation

coherent : ∀ {n} {Γ : Source.Context n} {t D : Source.Code n}
  → Source.Typ Γ t D → Annotation.Coherent (Sound.context Γ) t
coherent (Source.universe-rule i) = Annotation.universe i
coherent (Source.atom-rule h) = Annotation.atom h
coherent (Source.variable-rule i) = Annotation.free i
coherent (Source.application-rule {a} {b} {D} {E} {f} {x} hD hE hf hx) =
  Annotation.application (coherent hD) (coherent hE) (coherent hf) (coherent hx)
    (Sound.sound hD) Guards.family-typed Guards.function-typed (Sound.sound hx)
  where
  module Guards = Sound.Application a b D E f x
    (Sound.sound hD) (Sound.sound hE) (Sound.sound hf) (Sound.sound hx)
coherent (Source.conversion-rule ht hD e) = coherent ht
