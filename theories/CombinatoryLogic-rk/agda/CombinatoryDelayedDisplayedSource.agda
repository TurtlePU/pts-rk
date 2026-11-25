{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDisplayedSource where

-- Every represented source value gives an actual displayed base code.
-- The proof quotes a FORWARD typed raw realization, then compares its source
-- value; it never obtains typing by reversing a beta reduction.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import Cubical.HITs.PropositionalTruncation as PT
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryRealizedAlgebra as R
import CombinatoryStrongRepresentation as Representation
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryOriginalGraph as G
import CombinatoryOriginalContexts as Original
import CombinatoryOriginalConstructors as Form
import CombinatoryOriginalOperationReadout as Operations
import CombinatoryOriginalOperationComparison as Comparison
import CombinatoryOriginalScopedSoundness as Scoped
import CombinatoryOriginalSubstitutionQuotation as Substitution
import CombinatoryReadoutValues as Reflection
import CombinatoryRealizationRawSoundness as Sound
import CombinatoryDelayedDisplayedQuotation as Display
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedDirectPoints as Point
import CombinatoryDelayedDirectCertificates as Direct
import CombinatoryRankedExpansionContexts as Ranked
import CombinatoryIntrinsicCertificates as Old
import CombinatoryIntrinsicCertificatesNative as OldNative
import CombinatoryExpansionTyping as E
import CombinatoryExpansionTypingNative as Native
import CombinatoryIntrinsicSource as Source
import CombinatoryIntrinsicSourceSubstitution as Images
import CombinatoryNativeAnnotations as Ann
import NativeTyping as N
import NativeSubstitution as NativeSub
private module S = Annotated.CatalogueSource
private variable n m : Nat

module Interpret (operations : Operations.Operations) (readout : Sound.Readout)
  (scoped : Operations.Scoped operations readout)
  (extend-point : ∀ {n} (Ω : S.Context n) (r : Nat) (D : S.Code n) (v : C.Tm (S.world Ω))
    (rd : S.Realizes Ω D v) (p : C.tyOf v ≡ (zero , C.U r))
    → Sound.Readout.context readout (S.extend Ω r D v rd p)
      ≡ N.extend (Sound.Readout.context readout Ω) (Sound.Readout.subject readout Ω v)) where
  private module Quote = Comparison.Interpret operations readout scoped
  private module Read = Scoped.Interpret operations readout scoped
  private module Reflected = Reflection.Interpret readout
  private module Raw = Sound.Interpret readout
  private module Forward = Source.Interpret readout extend-point
  private module Arrows = Images.Interpret readout extend-point
  private module I = Sound.Readout readout

  ContextGraph : (Ω : S.Context n) → Set
  ContextGraph Ω = Display.ContextGraph (Ranked.old (Source.context Ω)) (S.world Ω) (S.environment Ω)

  realized : (Ω : S.Context n) → ContextGraph Ω → {code : S.Code n} {v : C.Tm (S.world Ω)}
    → S.Realizes Ω code v → G.Graph (S.environment Ω) (Old.expand code) v
  realized Ω c {code} {v} represented =
    let raw = Raw.realize represented
        checked = Raw.Result.checked raw
        original = NativeSub.typed-identity (Forward.Bridge.into (Forward.contexts Ω)) (Sound.Input.typed checked)
        typed = subst (λ Ξ → N.Typ Ξ (Ann.expand code) (Sound.Input.classifier checked))
          (sym (cong Native.context (Ranked.erase-old (Source.context Ω)))) original
        quoted = Quote.typing (Display.original-context c) typed
        subject = Original.Typed.subject quoted
        same = Reflected.values Ω (Original.Typed.value quoted) v
          (PT.map (λ h → N.beta-trans (N.beta-sym h) (Raw.Result.agrees raw)) (Read.canonical Ω subject))
    in subst (λ t → G.Graph (S.environment Ω) t v) (sym (OldNative.expand-agrees code)) (G.at-value same subject)

  contexts : (Ω : S.Context n) → ContextGraph Ω
  contexts S.empty = subst (Display.ContextGraph Ranked.empty C.empty) (funExt (λ ())) Display.empty
  contexts (S.extend Ω r D v rd p) =
    let previous = contexts Ω
        d = G.at-value (sym (Codes.code-decoded v p)) (realized Ω previous rd)
        extended = Display.extend previous (C.El r v p) d
    in subst (Display.ContextGraph (Ranked.old (Source.context (S.extend Ω r D v rd p))) (S.world (S.extend Ω r D v rd p)))
      (sym (Representation.environment-extension Ω r D v rd p)) extended

  context : (Ω : S.Context n) → Display.Context (D.Context.base (Source.context Ω))
  context Ω = Display.context (S.world Ω) (S.environment Ω) (contexts Ω)

  context-certificate : (Ω : S.Context n) → Direct.Good (D.Context.base (Source.context Ω))
  context-certificate Ω = Point.base-context (Forward.Bridge.good (Forward.contexts Ω))

  type : {Ω : S.Context n} {r : Nat} {code : S.Code n}
    → R.Type Ω r code → Display.Type (context Ω) r (D.Type.base code)
  type {Ω = Ω} A = Form.form (R.decode A)
    (G.at-value (sym (Codes.code-decoded (R.Type.value A) (R.Type.sorted A)))
      (realized Ω (contexts Ω) (R.Type.realizes A)))

  type-certificate : {Ω : S.Context n} {r : Nat} {code : S.Code n}
    → R.Type Ω r code → Direct.Form (D.Context.base (Source.context Ω)) r (D.Type.base code)
  type-certificate A = Point.base-type (Forward.type A)

  term : {Ω : S.Context n} {r : Nat} {code t : S.Code n} {A : R.Type Ω r code}
    → R.Term A t → Display.Term (context Ω) {r = r} {A = D.Type.base code} (type A) (D.Term.base t)
  term {Ω = Ω} t = Display.term (R.Term.value t) (R.Term.typed t) (realized Ω (contexts Ω) (R.Term.realizes t))

  term-certificate : {Ω : S.Context n} {r : Nat} {code t : S.Code n} {A : R.Type Ω r code}
    → R.Term A t → Direct.Has (D.Context.base (Source.context Ω)) (D.Term.base t) r (D.Type.base code)
  term-certificate t = Point.base-term (Forward.term t)

  substitution : (Ω : S.Context n) (Ψ : S.Context m) (σ : C.Sub (S.world Ω) (S.world Ψ))
    (codes : Old.Images n m)
    → ((i : Fin m) → S.Realizes Ω (Old.at codes i) (C.subTm (S.environment Ψ i) σ))
    → Display.Sub (context Ω) (context Ψ) (D.Substitution.base codes)
  substitution Ω Ψ σ codes variables = Substitution.result σ
    (λ i → subst (λ t → G.Graph (S.environment Ω) t (C.subTm (S.environment Ψ i) σ))
      (sym (Images.images-at codes i)) (realized Ω (contexts Ω) (variables i)))

  sub-certificate : (Ω : S.Context n) (Ψ : S.Context m) (σ : C.Sub (S.world Ω) (S.world Ψ))
    (codes : Old.Images n m)
    → ((i : Fin m) → S.Realizes Ω (Old.at codes i) (C.subTm (S.environment Ψ i) σ))
    → Direct.Sub (D.Context.base (Source.context Ω)) (D.Context.base (Source.context Ψ)) (D.Substitution.base codes)
  sub-certificate Ω Ψ σ codes variables = Point.base-substitution (Arrows.substitution Ω Ψ σ codes variables)
