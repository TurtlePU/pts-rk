{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryIntrinsicCoverage where

-- Uniform representation of ALL four actual Strong sorts by finite intrinsic
-- certificates. The necessary propositional truncations remain explicit:
-- this never chooses raw code from a quotient or invokes an encoder oracle.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (~_)
open import FiniteSyntax using (Fin; fzero; fsuc)
import Cubical.HITs.PropositionalTruncation as PT
open PT using (∥_∥₁; ∣_∣₁; squash₁)
import CatalogueStages as St
import StrongCombinatory as Q
import AnnotatedCombinatorySource as Annotated
import CombinatoryRealizedAlgebra as R
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryChurchSource as Carrier
import CombinatoryRepresentationFrames as Frames
import CombinatoryRepresentationGraph as Graph
import CombinatoryIntrinsicCertificates as C
import CombinatoryIntrinsicSource as Forward
import CombinatoryIntrinsicSourceSubstitution as ForwardSub
import CombinatoryRealizationRawSoundness as Sound
import NativeTyping as N
private module S = Annotated.CatalogueSource
private variable n m : Nat

Variables : (Ω : S.Context n) → (Fin m → Q.Tm (S.world Ω)) → Set
Variables {n} {m} Ω values = Σ (C.Images n m)
  (λ codes → (i : Fin m) → S.Realizes Ω (C.at codes i) (values i))

variables : (Ω : S.Context n) (m : Nat) (values : Fin m → Q.Tm (S.world Ω))
  → ∥ Variables Ω values ∥₁
variables Ω zero values = ∣ C.nil , (λ ()) ∣₁
variables Ω (suc m) values = PT.rec2 squash₁
  (λ (t , rt) (tail , rest) → ∣ C.cons t tail ,
    (λ i → St.fin-cases
      (λ i → S.Realizes Ω (C.at (C.cons t tail) i) (values i)) i rt rest) ∣₁)
  (Carrier.represented Ω (values fzero)) (variables Ω m (λ i → values (fsuc i)))

pull-sub : ∀ {Γ Δ} (F : Frames.Frame Γ) (G : Frames.Frame Δ) → Q.Sub Γ Δ
  → Q.Sub (S.world (Frames.context F)) (S.world (Frames.context G))
pull-sub F G σ = transport
  (λ i → Q.Sub (Frames.world-path F (~ i)) (Frames.world-path G (~ i))) σ

module Interpret (readout : Sound.Readout)
  (extend-point : ∀ {n} (Ω : S.Context n) (r : Nat) (D : S.Code n) (v : Q.Tm (S.world Ω))
    (rd : S.Realizes Ω D v) (p : Q.tyOf v ≡ (zero , Q.U r))
    → Sound.Readout.context readout (S.extend Ω r D v rd p)
      ≡ N.extend (Sound.Readout.context readout Ω) (Sound.Readout.subject readout Ω v)) where
  private module Source = Forward.Interpret readout extend-point
  private module Arrows = ForwardSub.Interpret readout extend-point

  record Context (Γ : Q.Con) : Set where
    constructor context
    field
      frame : Frames.Frame Γ
      good : C.Good (Forward.context (Frames.context frame))
    code : C.Con
    code = C.con (Frames.length frame) (Forward.context (Frames.context frame)) good

  contexts : (Γ : Q.Con) → ∥ Context Γ ∥₁
  contexts Γ = PT.map (λ F → context F (Source.Bridge.good (Source.contexts (Frames.context F))))
    (Graph.contexts Γ)

  record Type {Γ : Q.Con} {r : Nat} (F : Frames.Frame Γ) (A : Q.Ty Γ r) : Set where
    constructor type
    field
      code : S.Code (Frames.length F)
      value : R.Type (Frames.context F) r code
      decoded : R.decode value ≡ Frames.pull-type (Frames.world-path F) A
    certificate : C.Form (Forward.context (Frames.context F)) r code
    certificate = Source.type value

  types : ∀ {Γ r} (F : Frames.Frame Γ) (A : Q.Ty Γ r) → ∥ Type F A ∥₁
  types F A = PT.map (λ (D , represented) →
    type D (R.type (Codes.code pulled) represented (Codes.sorted pulled)) (Codes.decoded pulled))
    (Carrier.type-represented (Frames.context F) pulled)
    where pulled = Frames.pull-type (Frames.world-path F) A

  record Term {Γ : Q.Con} (F : Frames.Frame Γ) (t : Q.Tm Γ) : Set where
    constructor term
    field
      rank : Nat
      classifier subject : S.Code (Frames.length F)
      type-value : R.Type (Frames.context F) rank classifier
      value : R.Term type-value subject
      exact : R.Term.value value ≡ Frames.pull-term (Frames.world-path F) t
    certificate : C.Has (Forward.context (Frames.context F)) subject rank classifier
    certificate = Source.term value

  terms : ∀ {Γ} (F : Frames.Frame Γ) (t : Q.Tm Γ) → ∥ Term F t ∥₁
  terms F t = PT.rec2 squash₁ make
    (Carrier.type-represented Ω T) (Carrier.represented Ω value)
    where
    Ω = Frames.context F
    value = Frames.pull-term (Frames.world-path F) t
    a = fst (Q.tyOf value)
    T = snd (Q.tyOf value)
    make : Σ (S.Code _) (λ D → S.Realizes Ω D (Codes.code T))
      → Σ (S.Code _) (λ body → S.Realizes Ω body value) → ∥ Term F t ∥₁
    make (D , rd) (body , rt) = ∣ term a D body
      (R.type (Codes.code T) rd (Codes.sorted T))
      (R.term value rt (λ i → a , sym (Codes.decoded T) i)) refl ∣₁

  record Substitution {Γ Δ : Q.Con} (F : Frames.Frame Γ) (G : Frames.Frame Δ)
    (σ : Q.Sub Γ Δ) : Set where
    constructor substitution
    field
      code : C.Images (Frames.length F) (Frames.length G)
      represented : (i : Fin (Frames.length G)) → S.Realizes (Frames.context F) (C.at code i)
        (Q.subTm (S.environment (Frames.context G) i) (pull-sub F G σ))
    certificate : C.Sub (Forward.context (Frames.context F)) (Forward.context (Frames.context G)) code
    certificate = Arrows.substitution (Frames.context F) (Frames.context G) (pull-sub F G σ) code represented

  substitutions : ∀ {Γ Δ} (F : Frames.Frame Γ) (G : Frames.Frame Δ) (σ : Q.Sub Γ Δ)
    → ∥ Substitution F G σ ∥₁
  substitutions F G σ = PT.map (λ (codes , represented) → substitution codes represented)
    (variables (Frames.context F) (Frames.length G)
      (λ i → Q.subTm (S.environment (Frames.context G) i) (pull-sub F G σ)))
