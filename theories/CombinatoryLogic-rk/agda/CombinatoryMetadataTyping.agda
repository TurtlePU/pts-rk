{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryMetadataTyping where

-- Ordinary original-typing evidence for every canonical annotation. The
-- subject's main Native.Typ remains separate: these guards certify the
-- metadata that is absent from native readback. No normalization is assumed.
open import PTSPrelude
open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.Sigma.Base using (_×_)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryCanonicalMetadata as Canon
import CombinatoryCanonicalReadback as Read
import NativeTyping as Native
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

read : {Δ : C.Context n} {t : T.Code n} → Canon.Canonical Δ t → Native.Term n
read p = Read.read (Canon.normal p)

mutual
  Proper : (Γ : Native.Context n) {Δ : C.Context n} {t : T.Code n} → Canon.Canonical Δ t → Set
  Proper Γ (Canon.universe i) = Unit
  Proper Γ (Canon.neutral p) = ProperNeutral Γ p
  Proper Γ (Canon.function a D body nD nb) =
    Native.Typ Γ (read nD) (Raw.U a) × Proper Γ nD × Proper (Native.extend Γ (read nD)) nb
  Proper Γ (Canon.product a b D body nD nb) =
    Native.Typ Γ (read nD) (Raw.U a) ×
    Native.Typ (Native.extend Γ (read nD)) (read nb) (Raw.U b) ×
    Proper Γ nD × Proper (Native.extend Γ (read nD)) nb

  ProperNeutral : (Γ : Native.Context n) {Δ : C.Context n} {t : T.Code n} → Canon.Neutral Δ t → Set
  ProperNeutral Γ (Canon.free i) = Unit
  ProperNeutral Γ (Canon.application a b D body nD nb nf nx) =
    Native.Typ Γ (read nD) (Raw.U a) ×
    Native.Typ (Native.extend Γ (read nD)) (read nb) (Raw.U b) ×
    Native.Typ Γ (read (Canon.neutral nf)) (Raw.pi (read nD) (read nb)) ×
    Native.Typ Γ (read nx) (read nD) ×
    Proper Γ nD × Proper (Native.extend Γ (read nD)) nb × ProperNeutral Γ nf × Proper Γ nx
