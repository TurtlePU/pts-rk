{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatorySourceRetyping where

-- Recover an actual represented value's computed source classifier from an
-- independently supplied ORIGINAL typing of the SAME raw subject. This is
-- type uniqueness plus the finite-law quotient reflection, never subject
-- expansion or an assumed source classifier equation.
open import PTSPrelude
import Cubical.HITs.PropositionalTruncation as PT
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryRealizedAlgebra as R
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryStrongRepresentation as Representation
import CombinatoryChurchSource as Carrier
import CombinatoryRepresentedOriginal as Original
import CombinatoryRealizationRawSoundness as Sound
import CombinatoryNativeAnnotations as Ann
import NativeTyping as Native
import NativeInversion as Inversion
import BoundedReduction as Raw
private module S = Annotated.CatalogueSource

module Interpret (readout : Sound.Readout) where
  private module I = Sound.Readout readout
  private module Realize = Sound.Interpret readout

  typed : ∀ {n r} {Ω : S.Context n} {t D : S.Code n}
    {v : C.Tm (S.world Ω)} (rt : S.Realizes Ω t v) (A : R.Type Ω r D)
    → Native.Typ (I.context Ω) (Ann.expand t) (Ann.expand D)
    → C.tyOf v ≡ (r , R.decode A)
  typed {r = r} {Ω} {t} {D} {v} rt A ht =
    PT.rec (C.rankedSet (C.tyOf v) (r , R.decode A)) compare
      (Carrier.type-represented Ω (snd (C.tyOf v)))
    where
    a = fst (C.tyOf v)
    T = snd (C.tyOf v)
    compare : Σ (S.Code _) (λ d → S.Realizes Ω d (Codes.code T))
      → C.tyOf v ≡ (r , R.decode A)
    compare (d , rd) =
      let dType = R.type (Codes.code T) rd (Codes.sorted T)
          vt = R.term v rt (λ i → a , sym (Codes.decoded T) i)
      in (λ i → a , sym (Codes.decoded T) i)
        ∙ Original.types (S.environment Ω) d D (Codes.code T) (R.Type.value A)
          (Representation.represent rd) (Representation.represent (R.Type.realizes A))
          (I.wellformed Ω)
          (Sound.Input.coherent (Realize.Result.checked (Realize.realize rd)))
          (Sound.Input.coherent (Realize.Result.checked (Realize.realize (R.Type.realizes A))))
          (Realize.type-original dType) (Realize.type-original A)
          (Inversion.uniqueness (Realize.term-original {A = dType} vt) ht)
          (Codes.sorted T) (R.Type.sorted A)

  sorted : ∀ {n r} {Ω : S.Context n} {D : S.Code n}
    {v : C.Tm (S.world Ω)} → S.Realizes Ω D v
    → Native.Typ (I.context Ω) (Ann.expand D) (Raw.U r)
    → C.tyOf v ≡ (zero , C.U r)
  sorted {r = r} rd h = typed rd (R.universe r) h
    ∙ λ i → zero , C.El-univ r i

  term : ∀ {n r} {Ω : S.Context n} {t D : S.Code n}
    {v : C.Tm (S.world Ω)} → S.Realizes Ω t v → (A : R.Type Ω r D)
    → Native.Typ (I.context Ω) (Ann.expand t) (Ann.expand D) → R.Term A t
  term {v = v} rt A h = R.term v rt (typed rt A h)

  type : ∀ {n r} {Ω : S.Context n} {D : S.Code n}
    {v : C.Tm (S.world Ω)} → S.Realizes Ω D v
    → Native.Typ (I.context Ω) (Ann.expand D) (Raw.U r) → R.Type Ω r D
  type {v = v} rd h = R.type v rd (sorted rd h)
