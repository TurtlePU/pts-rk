{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDisplayedCoverage where

-- Uniform coverage of ALL four actual Strong sorts. The finite base codes
-- are selected only propositionally; no raw representative is chosen from
-- a quotient. Every selected code carries direct typing and a displayed
-- value equal to the requested source value (with its actual frame cast).
open import PTSPrelude
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import Cubical.HITs.PropositionalTruncation as PT
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryRealizedAlgebra as R
import CombinatoryRepresentationFrames as Frames
import CombinatoryIntrinsicCoverage as Old
import CombinatoryIntrinsicSource as Intrinsic
import CombinatoryOriginalOperationReadout as Operations
import CombinatoryRealizationRawSoundness as Sound
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedDirectCertificates as Direct
import CombinatoryDelayedDisplayedQuotation as Display
import CombinatoryDelayedDisplayedSource as Source
import CombinatoryOriginalConstructors as Form
import CombinatoryOriginalSubstitutionQuotation as Substitution
import NativeTyping as N
private module S = Annotated.CatalogueSource

module Interpret (operations : Operations.Operations) (readout : Sound.Readout)
  (scoped : Operations.Scoped operations readout)
  (extend-point : ∀ {n} (Ω : S.Context n) (r : Nat) (D : S.Code n) (v : C.Tm (S.world Ω))
    (rd : S.Realizes Ω D v) (p : C.tyOf v ≡ (zero , C.U r))
    → Sound.Readout.context readout (S.extend Ω r D v rd p)
      ≡ N.extend (Sound.Readout.context readout Ω) (Sound.Readout.subject readout Ω v)) where
  private module Coverage = Old.Interpret readout extend-point
  module Realize = Source.Interpret operations readout scoped extend-point

  context-code : ∀ {Γ} (F : Frames.Frame Γ) → D.Context (Frames.length F)
  context-code F = D.Context.base (Intrinsic.context (Frames.context F))

  context-value : ∀ {Γ} (F : Frames.Frame Γ) → Display.Context (context-code F)
  context-value F = Realize.context (Frames.context F)

  context-certificate : ∀ {Γ} (F : Frames.Frame Γ) → Direct.Good (context-code F)
  context-certificate F = Realize.context-certificate (Frames.context F)

  context-exact : ∀ {Γ} (F : Frames.Frame Γ) → Display.Context.world (context-value F) ≡ Γ
  context-exact = Frames.world-path

  record Context (Γ : C.Con) : Set where
    constructor context
    field frame : Frames.Frame Γ
    code : D.Context (Frames.length frame)
    code = context-code frame
    certificate : Direct.Good code
    certificate = context-certificate frame
    value : Display.Context code
    value = context-value frame
    exact : Display.Context.world value ≡ Γ
    exact = context-exact frame

  contexts : (Γ : C.Con) → ∥ Context Γ ∥₁
  contexts Γ = PT.map (λ p → context (Coverage.Context.frame p)) (Coverage.contexts Γ)

  record Type {Γ : C.Con} {r : Nat} (F : Frames.Frame Γ) (A : C.Ty Γ r) : Set where
    constructor type
    field original : Coverage.Type F A
    code : D.Type (Frames.length F)
    code = D.Type.base (Coverage.Type.code original)
    certificate : Direct.Form (context-code F) r code
    certificate = Realize.type-certificate (Coverage.Type.value original)
    value : Display.Type (context-value F) r code
    value = Realize.type (Coverage.Type.value original)
    exact : Form.Form.type value ≡ Frames.pull-type (Frames.world-path F) A
    exact = Coverage.Type.decoded original

  types : ∀ {Γ r} (F : Frames.Frame Γ) (A : C.Ty Γ r) → ∥ Type F A ∥₁
  types F A = PT.map type (Coverage.types F A)

  record Term {Γ : C.Con} (F : Frames.Frame Γ) (t : C.Tm Γ) : Set where
    constructor term
    field original : Coverage.Term F t
    rank : Nat
    rank = Coverage.Term.rank original
    classifier : D.Type (Frames.length F)
    classifier = D.Type.base (Coverage.Term.classifier original)
    subject : D.Term (Frames.length F)
    subject = D.Term.base (Coverage.Term.subject original)
    type-value : Display.Type (context-value F) rank classifier
    type-value = Realize.type (Coverage.Term.type-value original)
    certificate : Direct.Has (context-code F) subject rank classifier
    certificate = Realize.term-certificate (Coverage.Term.value original)
    value : Display.Term (context-value F) {r = rank} {A = classifier} type-value subject
    value = Realize.term (Coverage.Term.value original)
    exact : Display.Term.value value ≡ Frames.pull-term (Frames.world-path F) t
    exact = Coverage.Term.exact original

  terms : ∀ {Γ} (F : Frames.Frame Γ) (t : C.Tm Γ) → ∥ Term F t ∥₁
  terms F t = PT.map term (Coverage.terms F t)

  record Sub {Γ Δ : C.Con} (F : Frames.Frame Γ) (G : Frames.Frame Δ) (σ : C.Sub Γ Δ) : Set where
    constructor sub
    field original : Coverage.Substitution F G σ
    code : D.Substitution (Frames.length F) (Frames.length G)
    code = D.Substitution.base (Coverage.Substitution.code original)
    certificate : Direct.Sub (context-code F) (context-code G) code
    certificate = Realize.sub-certificate (Frames.context F) (Frames.context G) (Old.pull-sub F G σ)
      (Coverage.Substitution.code original) (Coverage.Substitution.represented original)
    value : Display.Sub (context-value F) (context-value G) code
    value = Realize.substitution (Frames.context F) (Frames.context G) (Old.pull-sub F G σ)
      (Coverage.Substitution.code original) (Coverage.Substitution.represented original)
    exact : Substitution.Result.arrow value ≡ Old.pull-sub F G σ
    exact = refl

  substitutions : ∀ {Γ Δ} (F : Frames.Frame Γ) (G : Frames.Frame Δ) (σ : C.Sub Γ Δ) → ∥ Sub F G σ ∥₁
  substitutions F G σ = PT.map sub (Coverage.substitutions F G σ)
