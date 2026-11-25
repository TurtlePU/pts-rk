{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalDeclarations where

-- Ordinary intrinsic context invariants. The executable variable rank and
-- classifier come directly from the source environment, never its evidence.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Unit using (tt)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalMetadata as Canon
import CombinatoryMetadataTyping as Meta
import CombinatoryNormalAlgebra as N
import CombinatoryNormalValues as V
import NativeTyping as Native
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n r : Nat

record Declarations (Γ : Native.Context n) (Δ : C.Context n) : Set where
  field
    evidence : (i : Fin n) → N.TypeEvidence Γ Δ (fst (Δ i)) (snd (Δ i))
    typed : (i : Fin n) → Native.Typ Γ (Raw.var i)
      (Meta.read (N.TypeEvidence.canonical (evidence i)))

lookup : {Γ : Native.Context n} {Δ : C.Context n} → Declarations Γ Δ → Fin n → V.Value Γ Δ
lookup {Δ = Δ} ds i = V.value (fst (Δ i))
  (N.normal-type (snd (Δ i)) (Declarations.evidence ds i))
  (N.normal-term (T.var i) (N.term-evidence (Canon.neutral (Canon.free i)) tt (Declarations.typed ds i)))

variable-code : {Γ : Native.Context n} {Δ : C.Context n} (ds : Declarations Γ Δ) (i : Fin n)
  → V.code (lookup ds i) ≡ T.var i
variable-code ds i = refl

variable-classifier : {Γ : Native.Context n} {Δ : C.Context n} (ds : Declarations Γ Δ) (i : Fin n)
  → V.classifier (lookup ds i) ≡ snd (Δ i)
variable-classifier ds i = refl

variable-read : {Γ : Native.Context n} {Δ : C.Context n} (ds : Declarations Γ Δ) (i : Fin n)
  → N.read-term (V.Value.term (lookup ds i)) ≡ Raw.var i
variable-read ds i = refl

-- These change only certificates. Callers derive the supplied original Typ
-- by forward preservation and conversion from the independent source rules.
as-type : {Γ : Native.Context n} {Δ : C.Context n} (v : V.Value Γ Δ) (r : Nat)
  → Native.Typ Γ (N.read-term (V.Value.term v)) (Raw.U r) → N.Type Γ Δ r
as-type v r h = N.normal-type (V.code v)
  (N.type-evidence (N.TermEvidence.canonical (N.Term.evidence (V.Value.term v)))
    (N.TermEvidence.proper (N.Term.evidence (V.Value.term v))) h)

at-type : {Γ : Native.Context n} {Δ : C.Context n} (v : V.Value Γ Δ) (D : N.Type Γ Δ r)
  → Native.Typ Γ (N.read-term (V.Value.term v)) (N.read-type D) → N.Term D
at-type v D h = N.normal-term (V.code v)
  (N.term-evidence (N.TermEvidence.canonical (N.Term.evidence (V.Value.term v)))
    (N.TermEvidence.proper (N.Term.evidence (V.Value.term v))) h)
