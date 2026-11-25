{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryMetadataExamples where

-- Simultaneously replace F by identity and retain f in a context where
-- f : Πx:(F U₀).U₀ and x : F U₀. The subject f x is already neutral; its DOMAIN metadata
-- contains the new identity redex. The equality compares every output field.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Maybe using (just)
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryCanonicalMetadata as Canon
import CombinatoryMetadataHereditary as H
private module T = A.Syntax A.CatalogueAtom

private
  U₀ : ∀ {n} → T.Code n
  U₀ = T.universe zero

  arrow : T.Code zero
  arrow = Atom.product Atom.empty zero zero U₀ U₀

  ΓF : C.Context 1
  ΓF i = 1 , T.rename (λ ()) arrow

  Γ : C.Context 2
  Γ = Atom.extend ΓF zero U₀

  D₁ : T.Code 1
  D₁ = T.application zero zero U₀ (C.compile-fixed ΓF zero U₀ U₀) (T.var fzero) U₀

  Ψf : C.Context 2
  Ψf = Atom.extend ΓF 1 (Atom.product ΓF zero zero D₁ U₀)

  D₂ : T.Code 2
  D₂ = T.application zero zero U₀ (C.compile-fixed Ψf zero U₀ U₀) (T.var (fsuc fzero)) U₀

  Ψ : C.Context 3
  Ψ = Atom.extend Ψf zero D₂

  identity : T.Code 2
  identity = C.compile-fixed Γ zero U₀ (T.var fzero)

  σ : Fin 3 → T.Code 2
  σ i = St.fin-cases (λ _ → T.Code 2) i (T.var fzero)
    (λ j → St.fin-cases (λ _ → T.Code 2) j (T.var (fsuc fzero)) (λ _ → identity))

  D : T.Code 3
  D = T.application zero zero U₀ (C.compile-fixed Ψ zero U₀ U₀) (T.var (fsuc (fsuc fzero))) U₀

  source : T.Code 3
  source = T.application zero zero D (C.compile-fixed Ψ zero D U₀) (T.var (fsuc fzero)) (T.var fzero)

  expected : T.Code 2
  expected = T.application zero zero U₀ (C.compile-fixed Γ zero U₀ U₀) (T.var (fsuc fzero)) (T.var fzero)

  domain-canonical : Canon.Canonical Ψ D
  domain-canonical = Canon.neutral (Canon.application zero zero U₀ U₀
    (Canon.universe zero) (Canon.universe zero) (Canon.free (fsuc (fsuc fzero))) (Canon.universe zero))

  source-canonical : Canon.Canonical Ψ source
  source-canonical = Canon.neutral (Canon.application zero zero D U₀
    domain-canonical (Canon.universe zero) (Canon.free (fsuc fzero)) (Canon.neutral (Canon.free fzero)))

metadata-redex-computes : H.hereditary 1 Γ σ source ≡ just expected
metadata-redex-computes = refl

-- The test subject and all metadata are typed by the original native rules;
-- this is not merely a syntactically accepted malformed example.
import NativeTyping as Native
import BoundedReduction as Raw
import CombinatoryMetadataTyping as Metadata
open import Cubical.Data.Unit using (tt)

private
  native-arrow : Native.Term zero
  native-arrow = Raw.pi (Raw.U zero) (Raw.U zero)
  native-F : Native.Context 1
  native-F = Native.extend Native.empty native-arrow
  native-f : Native.Context 2
  native-f = Native.extend native-F (Raw.pi (Raw.app (Raw.var fzero) (Raw.U zero)) (Raw.U zero))
  native-source : Native.Context 3
  native-source = Native.extend native-f (Raw.app (Raw.var (fsuc fzero)) (Raw.U zero))

source-native-typed : Native.Typ native-source (Raw.app (Raw.var (fsuc fzero)) (Raw.var fzero)) (Raw.U zero)
source-native-typed = Native.application (Native.lookup-var (fsuc fzero)) (Native.lookup-var fzero)

source-metadata-typed : Metadata.Proper native-source source-canonical
source-metadata-typed =
  Native.application (Native.lookup-var (fsuc (fsuc fzero))) (Native.universe zero) ,
  Native.universe zero , Native.lookup-var (fsuc fzero) , Native.lookup-var fzero ,
  (Native.universe zero , Native.universe zero , Native.lookup-var (fsuc (fsuc fzero)) , Native.universe zero ,
    tt , tt , tt , tt) , tt , tt , tt

source-native-wellformed : Native.WellFormed native-source
source-native-wellformed = Native.wf-extend
  (Native.wf-extend
    (Native.wf-extend Native.wf-empty (Native.product (Native.universe zero) (Native.universe zero)))
    (Native.product (Native.application (Native.lookup-var fzero) (Native.universe zero)) (Native.universe zero)))
  (Native.application (Native.lookup-var (fsuc fzero)) (Native.universe zero))
