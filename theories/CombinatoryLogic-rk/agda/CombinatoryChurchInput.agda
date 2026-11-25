{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryChurchInput where

-- A concrete normalizer-input contract derived from the structural source
-- realization. This module is CONDITIONAL on an ordinary source/native
-- readout; no instance is claimed until the full interpreter is checked.
open import PTSPrelude
open import BinderFreeCore using (Ty)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import FiniteSyntax using (fzero)
import SKSource as L
import SKSourceEquality as View
import AnnotatedCombinatorySource as Annotated
import CombinatoryRealizationRawSoundness as Sound
import CombinatoryChurchRealization as Church
import CombinatoryChurchEncoding as Encode
import CombinatoryChurchSurface as Surface
import CombinatoryChurchEncodingSound as Expansion
import CombinatoryChurchTyping as Typing
import CombinatoryNativeAnnotations as Ann
import NativeTyping as Native
import NativePreservation as Preservation
import NativeConfluence as Confluence
import BoundedReduction as Raw
import PTSNormal as Normal
import PTSNormalAdequacy as Adequacy
private module S = Annotated.CatalogueSource

private
  EmptyAt : (n : Nat) → Native.Context n → Set
  EmptyAt zero Γ = Γ ≡ Native.empty
  EmptyAt (suc n) Γ = Unit
  empty-at : ∀ {n} (Γ : Native.Context n) → EmptyAt n Γ
  empty-at Native.empty = refl
  empty-at (Native.extend Γ A) = tt
  empty-context : (Γ : Native.Context zero) → Γ ≡ Native.empty
  empty-context = empty-at

module FromReadout (readout : Sound.Readout) where
  private
    module I = Sound.Readout readout
    module Proof = Sound.Interpret readout

  input : ∀ {D} {t : L.Source L.ε D} → Encode.Pure t
    → Sound.Input Native.empty (Surface.close (View.forget t))
  input {D} {t} pure = subst (λ Γ → Sound.Input Γ (Surface.close (View.forget t)))
    (empty-context (I.context S.empty))
    (Proof.term-input (Church.surface-realizes {D = D} {t = t} pure))

  -- Its original classifier is recovered by forward subject preservation and
  -- original type uniqueness, not by typing the expanded program backwards.
  original-typed : ∀ {D} {t : L.Source L.ε D} → Encode.Pure t
    → Native.Typ Native.empty (Ann.expand (Surface.close (View.forget t)))
      (Raw.pi (Raw.U zero) (Expansion.code D fzero))
  original-typed {D} {t} pure = Native.conversion (Sound.Input.typed checked)
    (snd (Preservation.type-correct Native.wf-empty (Typing.closed-typed pure)))
    (Preservation.type-stability Native.wf-empty (Sound.Input.typed checked)
      (Typing.closed-typed pure) (Confluence.steps-beta (Expansion.surface-steps t)))
    where checked = input {D = D} {t = t} pure

  normalize : ∀ {D} {t : L.Source L.ε D} → Encode.Pure t → Normal.Tm Normal.ε
  normalize {D} {t} pure = Normal.normalize Normal.ε (Surface.close (View.forget t))
    (Sound.Input.coherent (input {D = D} {t = t} pure))

  preserve : ∀ {D} {t u : L.Source L.ε D} (pt : Encode.Pure t) (pu : Encode.Pure u)
    → Native.Beta (Expansion.close t) (Expansion.close u) → normalize pt ≡ normalize pu
  preserve {D} {t} {u} pt pu e = Adequacy.normalization-complete Normal.ε
    (Surface.close (View.forget t)) (Surface.close (View.forget u))
    (Sound.Input.coherent (input {D = D} {t = t} pt))
    (Sound.Input.coherent (input {D = D} {t = u} pu)) (Expansion.surface-preserve t u e)

  reflect : ∀ {D} {t u : L.Source L.ε D} (pt : Encode.Pure t) (pu : Encode.Pure u)
    → normalize pt ≡ normalize pu → Native.Beta (Expansion.close t) (Expansion.close u)
  reflect {D} {t} {u} pt pu e = Expansion.surface-reflect t u
    (Adequacy.normalization-reflect Normal.ε
      (Surface.close (View.forget t)) (Surface.close (View.forget u))
      (Sound.Input.coherent (input {D = D} {t = t} pt))
      (Sound.Input.coherent (input {D = D} {t = u} pu)) e)

-- Neither interpretation proofs nor different source typing histories
-- enter the closed computational data of the principal normal presentation.
history : (readout readout′ : Sound.Readout) {D : Ty} {t : L.Source L.ε D}
  (p q : Encode.Pure t) → FromReadout.normalize readout p ≡ FromReadout.normalize readout′ q
history readout readout′ p q = refl
