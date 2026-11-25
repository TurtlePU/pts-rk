{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalClassifierAgreement where

-- A normal intrinsic term's classifier agrees with any original normal
-- classifier of the same subject, by original typing uniqueness/confluence.
open import PTSPrelude
import CombinatoryAnnotatedBracket as C
import CombinatoryNormalAlgebra as N
import CombinatoryCanonicalMetadata as Canon
import CombinatoryCanonicalInputs as Normal
import DependentStrongImages as Strong
import NativeTyping as Native
import NativeInversion as Inversion
import NativeConfluence as Confluence
import BoundedReduction as Raw

abstract
  agrees : {n r : Nat} {Γ : Native.Context n} {Δ : C.Context n} {D : N.Type Γ Δ r}
    (t : N.Term D) (s B : Native.Term n)
    → N.read-term t ≡ s → Native.Typ Γ s B → Raw.Normal B → N.read-type D ≡ B
  agrees {Γ = Γ} {D = D} t s B eq ht hn = Confluence.normal-beta-unique
    (Strong.readback-normal (Normal.strong (Canon.normal (N.TypeEvidence.canonical (N.Type.evidence D))))) hn
    (Inversion.uniqueness (N.TermEvidence.typed (N.Term.evidence t))
      (subst (λ u → Native.Typ Γ u B) (sym eq) ht))
