{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRepresentedReadout where

-- Reflection at arbitrary represented source values. This module uses the
-- explicitly strengthened finite-equality source quotient, and only ordinary
-- Readout laws for native semantics. No source classifier equality is assumed.
open import PTSPrelude
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryRealizedAlgebra as R
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryStrongRepresentation as Representation
import CombinatoryChurchSource as Carrier
import CombinatoryRepresentedOriginal as Original
import CombinatoryRealizationRawSoundness as Sound
import CombinatoryLiteralPatterns as P
import CombinatoryLiteralEquality as E
import CombinatoryLiteralEqualityInterpretation as EqSound
import CombinatoryLiteralPatternInterpretation as Expand
import CombinatoryNativeAnnotations as Ann
import DependentBracketImages as Runtime
import NativeTyping as N
import NativeInversion as Inversion
private module S = Annotated.CatalogueSource
private variable n : Nat

module Interpret (readout : Sound.Readout) where
  private module I = Sound.Readout readout
  private module Raw = Sound.Interpret readout

  types : (Ω : S.Context n) {a b : Nat} (D : C.Ty (S.world Ω) a) (E : C.Ty (S.world Ω) b)
    → ∥ N.Beta (I.subject Ω (Codes.code D)) (I.subject Ω (Codes.code E)) ∥₁
    → (a , D) ≡ (b , E)
  types Ω {a} {b} D E beta = PT.rec3 (C.rankedSet (a , D) (b , E))
    compare (Carrier.type-represented Ω D) (Carrier.type-represented Ω E) beta
    where
    compare : (d : Σ (S.Code _) (λ t → S.Realizes Ω t (Codes.code D)))
      (e : Σ (S.Code _) (λ t → S.Realizes Ω t (Codes.code E)))
      → N.Beta (I.subject Ω (Codes.code D)) (I.subject Ω (Codes.code E))
      → (a , D) ≡ (b , E)
    compare (d , rd) (e , re) p =
      let left = Raw.realize rd
          right = Raw.realize re
          dType = R.type (Codes.code D) rd (Codes.sorted D)
          eType = R.type (Codes.code E) re (Codes.sorted E)
      in (λ i → a , sym (Codes.decoded D) i)
        ∙ Original.types (S.environment Ω) d e (Codes.code D) (Codes.code E)
            (Representation.represent rd) (Representation.represent re)
            (I.wellformed Ω)
            (Sound.Input.coherent (Raw.Result.checked left))
            (Sound.Input.coherent (Raw.Result.checked right))
            (Raw.type-original dType) (Raw.type-original eType)
            (N.beta-trans (Raw.Result.agrees left) (N.beta-trans p (N.beta-sym (Raw.Result.agrees right))))
            (Codes.sorted D) (Codes.sorted E)
        ∙ (λ i → b , Codes.decoded E i)

  reflected : {Ω : S.Context n} {t u : S.Code n} {v w : C.Tm (S.world Ω)}
    → S.Realizes Ω t v → S.Realizes Ω u w
    → N.Beta (Ann.expand t) (Ann.expand u) → v ≡ w
  reflected {Ω = Ω} {t} {u} {v} {w} rt ru beta =
    PT.rec2 (C.setTm v w) compare
      (Carrier.type-represented Ω (snd (C.tyOf v)))
      (Carrier.type-represented Ω (snd (C.tyOf w)))
    where
    a = fst (C.tyOf v)
    b = fst (C.tyOf w)
    D = snd (C.tyOf v)
    E = snd (C.tyOf w)
    compare : (d : Σ (S.Code _) (λ code → S.Realizes Ω code (Codes.code D)))
      (e : Σ (S.Code _) (λ code → S.Realizes Ω code (Codes.code E))) → v ≡ w
    compare (d , rd) (e , re) =
      let dType = R.type (Codes.code D) rd (Codes.sorted D)
          eType = R.type (Codes.code E) re (Codes.sorted E)
          vt = R.term v rt (λ i → a , sym (Codes.decoded D) i)
          wt = R.term w ru (λ i → b , sym (Codes.decoded E) i)
      in Original.complete (S.environment Ω) t u d e v w (Codes.code D) (Codes.code E)
          (Representation.represent rt) (Representation.represent ru)
          (Representation.represent rd) (Representation.represent re)
          (I.wellformed Ω)
          (Sound.Input.coherent (Raw.Result.checked (Raw.realize rt)))
          (Sound.Input.coherent (Raw.Result.checked (Raw.realize ru)))
          (Sound.Input.coherent (Raw.Result.checked (Raw.realize rd)))
          (Sound.Input.coherent (Raw.Result.checked (Raw.realize re)))
          (Raw.type-original dType) (Raw.type-original eType)
          (Raw.term-original {A = dType} vt) (Raw.term-original {A = eType} wt)
          beta (Codes.sorted D) (Codes.sorted E) (R.Term.typed vt) (R.Term.typed wt)

  literal-reflected : {Ω : S.Context n} {t u : S.Code n} {v w : C.Tm (S.world Ω)}
    → S.Realizes Ω t v → S.Realizes Ω u w
    → E._≈_ (P.erase t) (P.erase u) → v ≡ w
  literal-reflected {t = t} {u} rt ru eq = reflected rt ru
    (N.beta-trans (Inversion.beta-path (sym (cong Runtime.expand (Expand.erase t))))
      (N.beta-trans (EqSound.sound eq) (Inversion.beta-path (cong Runtime.expand (Expand.erase u)))))
