{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchIntrinsicSourceEquality where

-- Actual source type/term/substitution paths use the very same135-method
-- native family as independent context equality and all formation proofs.
-- The family retains the entire computational judgment as its Tree index.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Unit using (Unit)
import StrongCombinatory as Q
import AnnotatedCombinatorySource as A
import CombinatoryRealizedAlgebra as R
import CombinatoryIntrinsicCertificates as C
import CombinatoryIntrinsicSource as Source
import CombinatoryIntrinsicEqualitySource as Transfer
import CombinatoryIntrinsicEqualityProofs as Proof
import NativeChurchIntrinsicEquality as Native
import CombinatoryRealizationRawSoundness as Sound
import NativeTyping as N
private module S = A.CatalogueSource

module Interpret (readout : Sound.Readout)
  (extend-point : ∀ {n} (Ω : S.Context n) (r : Nat) (D : S.Code n) (v : Q.Tm (S.world Ω))
    (rd : S.Realizes Ω D v) (p : Q.tyOf v ≡ (zero , Q.U r))
    → Sound.Readout.context readout (S.extend Ω r D v rd p)
      ≡ N.extend (Sound.Readout.context readout Ω) (Sound.Readout.subject readout Ω v)) where
  private module F = Transfer.Interpret readout extend-point

  data Equation : Set where
    types : ∀ {n a b} {Ω : S.Context n} {D F : S.Code n}
      (A : R.Type Ω a D) (B : R.Type Ω b F)
      → (a , R.decode A) ≡ (b , R.decode B) → Equation
    terms : ∀ {n a b} {Ω : S.Context n} {D F t u : S.Code n}
      {A : R.Type Ω a D} {B : R.Type Ω b F} (v : R.Term A t) (w : R.Term B u)
      → R.Term.value v ≡ R.Term.value w → Equation
    substitutions : ∀ {n m} (Ω : S.Context n) (Ψ : S.Context m)
      (σ τ : Q.Sub (S.world Ω) (S.world Ψ)) (left right : C.Images n m)
      (ls : (i : Fin m) → S.Realizes Ω (C.at left i) (Q.subTm (S.environment Ψ i) σ))
      (rs : (i : Fin m) → S.Realizes Ω (C.at right i) (Q.subTm (S.environment Ψ i) τ))
      → σ ≡ τ → Equation

  judgment : Equation → Proof.Judgment
  judgment (types {a = a} {b} {Ω} {D} {F} A B p) = Proof.type-at (Source.context Ω) a D b F
  judgment (terms {a = a} {b} {Ω} {D} {F} {t} {u} v w p) = Proof.term-at (Source.context Ω) t a D u b F
  judgment (substitutions Ω Ψ σ τ left right ls rs p) =
    Proof.sub-at (Source.context Ω) (Source.context Ψ) left right

  certificate : (e : Equation) → Proof.Certificate (judgment e)
  certificate (types A B p) = F.types A B p
  certificate (terms v w p) = F.terms v w p
  certificate (substitutions Ω Ψ σ τ left right ls rs p) = F.substitutions Ω Ψ σ τ left right ls rs p

  module Realization = Native.Church.Certificates Equation (λ e → Proof.index (judgment e))
    (λ _ → Unit) (λ e _ → Proof.represented (judgment e) (certificate e))
  open Realization public
