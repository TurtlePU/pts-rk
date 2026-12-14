{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryIntrinsicSource where

-- Exact code-preserving transfer from the intrinsic source. The parameters
-- are ordinary semantic point equations for contexts, not a raw typing or
-- certificate theorem. Raw/semantic context conversion is derived below by
-- ORIGINAL typed identities, in both directions.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import BoundedReduction as Raw
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import StrongCombinatory as Q
import AnnotatedCombinatorySource as A
import CombinatoryRealizedAlgebra as R
import CombinatoryRealizationRawSoundness as Sound
import CombinatoryNativeAnnotations as An
import CombinatoryIntrinsicCertificates as C
import CombinatoryIntrinsicCertificatesNative as CN
private module S = A.CatalogueSource
private variable n : Nat

context : S.Context n → C.Context n
context S.empty = C.empty
context (S.extend Ω r D v d p) = C.extend (context Ω) r D

Map : N.Context n → N.Context n → Set
Map Γ Δ = (i : Fin _) → N.Typ Δ (Raw.var i) (N.lookup Γ i)

lift-map : {Γ Δ : N.Context n} {A B : N.Term n} {a : Nat}
  → Map Γ Δ → N.Typ Δ A (Raw.U a) → N.Beta A B
  → Map (N.extend Γ A) (N.extend Δ B)
lift-map {Γ = Γ} {Δ} {A} {B} f hA e i = St.fin-cases
  (λ i → N.Typ (N.extend Δ B) (Raw.var i) (N.lookup (N.extend Γ A) i)) i
  (N.conversion (N.lookup-var fzero) (Sub.weakening hA) (Algebra.beta-rename fsuc (N.beta-sym e)))
  (λ j → Sub.weakening (f j))

coherent-map : {Γ Δ : N.Context n} {t : S.Code n}
  → Map Γ Δ → An.Coherent Γ t → An.Coherent Δ t
coherent-map f (An.universe r) = An.universe r
coherent-map f (An.atom h) = An.atom h
coherent-map f (An.free i) = An.free i
coherent-map f (An.application d e p q hD hE hf hx) =
  An.application (coherent-map f d) (coherent-map f e) (coherent-map f p) (coherent-map f q)
    (Sub.typed-identity f hD) (Sub.typed-identity f hE) (Sub.typed-identity f hf) (Sub.typed-identity f hx)

module Interpret (readout : Sound.Readout)
  (extend-point : ∀ {n} (Ω : S.Context n) (r : Nat) (D : S.Code n) (v : Q.Tm (S.world Ω))
    (rd : S.Realizes Ω D v) (p : Q.tyOf v ≡ (zero , Q.U r))
    → Sound.Readout.context readout (S.extend Ω r D v rd p)
      ≡ N.extend (Sound.Readout.context readout Ω) (Sound.Readout.subject readout Ω v)) where
  private
    module I = Sound.Readout readout
    module Original = Sound.Interpret readout

  record Bridge (Ω : S.Context n) : Set where
    constructor bridge
    field
      good : C.Good (context Ω)
      into : Map (I.context Ω) (CN.context (context Ω))
      out : Map (CN.context (context Ω)) (I.context Ω)

  contexts : (Ω : S.Context n) → Bridge Ω
  contexts S.empty = bridge C.empty (λ ()) (λ ())
  contexts (S.extend Ω r D v rd p) =
    let previous = contexts Ω
        A = R.type v rd p
        raw-declaration = CN.retype (sym (CN.expand-agrees D)) refl (Original.type-original A)
        declaration = Sub.typed-identity (Bridge.into previous) raw-declaration
        coherent = CN.coherent-complete
          (coherent-map (Bridge.into previous) (Sound.Input.coherent (Original.input-of rd)))
        agrees = N.beta-trans (subst (λ t → N.Beta t (An.expand D)) (sym (CN.expand-agrees D)) N.beta-refl)
          (Original.Result.agrees (Original.realize rd))
        inward = lift-map {Γ = I.context Ω} {Δ = CN.context (context Ω)} (Bridge.into previous)
          (Sub.typed-identity (Bridge.into previous) (I.sorted Ω r v p)) (N.beta-sym agrees)
        outward = lift-map {Γ = CN.context (context Ω)} {Δ = I.context Ω} (Bridge.out previous) raw-declaration agrees
        point = extend-point Ω r D v rd p
    in bridge (C.extend (Bridge.good previous) coherent (CN.serialize declaration))
      (subst (λ Γ → Map Γ (CN.context (context (S.extend Ω r D v rd p)))) (sym point) inward)
      (subst (λ Γ → Map (CN.context (context (S.extend Ω r D v rd p))) Γ) (sym point) outward)

  type : {Ω : S.Context n} {r : Nat} {D : S.Code n}
    → R.Type Ω r D → C.Form (context Ω) r D
  type {Ω = Ω} A =
    let b = contexts Ω
    in CN.form-complete (CN.type-evidence (CN.context-sound (Bridge.good b))
      (coherent-map (Bridge.into b) (Sound.Input.coherent (Original.input-of (R.Type.realizes A))))
      (Sub.typed-identity (Bridge.into b) (Original.type-original A)))

  term : {Ω : S.Context n} {r : Nat} {D t : S.Code n} {A : R.Type Ω r D}
    → R.Term A t → C.Has (context Ω) t r D
  term {Ω = Ω} {A = A} t =
    let b = contexts Ω
    in CN.term-complete (CN.term-evidence (CN.form-sound (type A))
      (coherent-map (Bridge.into b) (Sound.Input.coherent (Original.input-of (R.Term.realizes t))))
      (Sub.typed-identity (Bridge.into b) (Original.term-original t)))
