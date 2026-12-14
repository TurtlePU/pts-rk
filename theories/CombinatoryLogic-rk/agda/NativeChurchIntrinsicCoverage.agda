{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchIntrinsicCoverage where

-- Every actual Strong sort has finite witnesses with actual original-typed
-- Church programs in the same 128-method family. Propositional existence is
-- retained: these statements do not choose representatives of a quotient.
open import PTSPrelude
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.PropositionalTruncation as PT
open PT using (∥_∥₁)
import StrongCombinatory as Q
import AnnotatedCombinatorySource as A
import CombinatoryRepresentationFrames as Frames
import CombinatoryIntrinsicCoverage as Coverage
import CombinatoryIntrinsicRuleProofs as Proof
import CombinatoryRealizationRawSoundness as Sound
import NativeChurchIntrinsicCertificates as Native
import NativeChurchIntrinsicSource as Source
import NativeTyping as N
private module S = A.CatalogueSource

module Interpret (readout : Sound.Readout)
  (extend-point : ∀ {n} (Ω : S.Context n) (r : Nat) (D : S.Code n) (v : Q.Tm (S.world Ω))
    (rd : S.Realizes Ω D v) (p : Q.tyOf v ≡ (zero , Q.U r))
    → Sound.Readout.context readout (S.extend Ω r D v rd p)
      ≡ N.extend (Sound.Readout.context readout Ω) (Sound.Readout.subject readout Ω v)) where
  module C = Coverage.Interpret readout extend-point
  module Realization = Source.Interpret readout extend-point

  data Witness : Set where
    con : ∀ {Γ} → C.Context Γ → Witness
    ty : ∀ {Γ r} {F : Frames.Frame Γ} {A : Q.Ty Γ r} → C.Type F A → Witness
    tm : ∀ {Γ} {F : Frames.Frame Γ} {t : Q.Tm Γ} → C.Term F t → Witness
    arrow : ∀ {Γ Δ} {F : Frames.Frame Γ} {G : Frames.Frame Δ} {σ : Q.Sub Γ Δ}
      → C.Substitution F G σ → Witness

  source : Witness → Realization.Judgment
  source (con p) = Realization.con (Frames.context (C.Context.frame p))
  source (ty p) = Realization.ty (C.Type.value p)
  source (tm p) = Realization.tm (C.Term.value p)
  source (arrow {F = F} {G} {σ} p) = Realization.arrow (Frames.context F) (Frames.context G)
    (Coverage.pull-sub F G σ) (C.Substitution.code p) (C.Substitution.represented p)

  module Programs = Native.Church.Certificates Witness
    (λ W → Proof.index (Realization.intrinsic (source W))) (λ _ → Unit)
    (λ W _ → Proof.represented (Realization.intrinsic (source W)) (Realization.certificate (source W)))
  open Programs public

  contexts : ∀ {n} (Δ : N.Context n) (r q : Nat) (Γ : Q.Con)
    → ∥ Σ (C.Context Γ) (λ w → N.Typ Δ (certificate-program r q (con w) tt)
        (certificate-type r q (con w))) ∥₁
  contexts Δ r q Γ = PT.map (λ w → w , certificate-typed Δ r q (con w) tt) (C.contexts Γ)

  types : ∀ {n Γ a} (Δ : N.Context n) (r q : Nat) (F : Frames.Frame Γ) (A : Q.Ty Γ a)
    → ∥ Σ (C.Type F A) (λ w → N.Typ Δ (certificate-program r q (ty w) tt)
        (certificate-type r q (ty w))) ∥₁
  types Δ r q F A = PT.map (λ w → w , certificate-typed Δ r q (ty w) tt) (C.types F A)

  terms : ∀ {n Γ} (Δ : N.Context n) (r q : Nat) (F : Frames.Frame Γ) (t : Q.Tm Γ)
    → ∥ Σ (C.Term F t) (λ w → N.Typ Δ (certificate-program r q (tm w) tt)
        (certificate-type r q (tm w))) ∥₁
  terms Δ r q F t = PT.map (λ w → w , certificate-typed Δ r q (tm w) tt) (C.terms F t)

  substitutions : ∀ {n Γ Θ} (Δ : N.Context n) (r q : Nat)
    (F : Frames.Frame Γ) (G : Frames.Frame Θ) (σ : Q.Sub Γ Θ)
    → ∥ Σ (C.Substitution F G σ) (λ w → N.Typ Δ (certificate-program r q (arrow w) tt)
        (certificate-type r q (arrow w))) ∥₁
  substitutions Δ r q F G σ = PT.map
    (λ w → w , certificate-typed Δ r q (arrow w) tt) (C.substitutions F G σ)
