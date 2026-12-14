{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedNormal where

-- Canonical carriers store only source data and irrelevant check-success.
-- Relevant original typing is reconstructed, never assumed irrelevant.
open import PTSPrelude
import CombinatoryChecked as Checked
import CombinatoryNormalContexts as Old
import CombinatoryNormalAlgebra as N
import CombinatoryNormalCertificates as Cert
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryMetadataWitnesses as Witness
import NativeTyping as Native
import NativeInversion as Inversion
private module T = A.Syntax A.CatalogueAtom
private variable n r : Nat

record Con (n : Nat) : Set where
  constructor context
  field
    telescope : Old.Telescope n
    .valid : Checked.Succeeds (Old.check telescope)

context-evidence : (Γ : Con n) → Old.Evidence (Con.telescope Γ)
context-evidence (context Γ p) = Checked.select (Old.check Γ) p

backend-context : Con n → Old.Context n
backend-context Γ = Old.context (Con.telescope Γ) (context-evidence Γ)

native : Con n → Native.Context n
native Γ = Old.decode (Con.telescope Γ)
scope : Con n → C.Context n
scope Γ = Old.declarations (Con.telescope Γ)

wellformed : (Γ : Con n) → Native.WellFormed (native Γ)
wellformed Γ = Old.wellformed (context-evidence Γ)

from-context : Old.Context n → Con n
from-context Γ = context (Old.Context.telescope Γ) (Checked.witness (Old.complete (Old.Context.evidence Γ)))

record Ty (Γ : Con n) (r : Nat) : Set where
  constructor type
  field
    code : T.Code n
    .valid : Checked.Succeeds (Cert.check-type (native Γ) (scope Γ) r code)

type-evidence : {Γ : Con n} (A : Ty Γ r) → N.TypeEvidence (native Γ) (scope Γ) r (Ty.code A)
type-evidence {r = r} {Γ = Γ} (type code p) = Checked.select (Cert.check-type (native Γ) (scope Γ) r code) p

backend-type : {Γ : Con n} → Ty Γ r → N.Type (native Γ) (scope Γ) r
backend-type A = N.normal-type (Ty.code A) (type-evidence A)

from-type : {Γ : Con n} → N.Type (native Γ) (scope Γ) r → Ty Γ r
from-type {Γ = Γ} A = type (N.Type.code A)
  (Checked.witness (Cert.complete-type (wellformed Γ) (N.Type.evidence A)))

record Tm {Γ : Con n} (A : Ty Γ r) : Set where
  constructor term
  field
    code : T.Code n
    .valid : Checked.Succeeds (Cert.check-term (backend-type A) code)

term-evidence : {Γ : Con n} {A : Ty Γ r} (t : Tm A)
  → N.TermEvidence (backend-type A) (Tm.code t)
term-evidence {A = A} (term code p) = Checked.select (Cert.check-term (backend-type A) code) p

backend-term : {Γ : Con n} {A : Ty Γ r} → Tm A → N.Term (backend-type A)
backend-term t = N.normal-term (Tm.code t) (term-evidence t)

from-term : {Γ : Con n} {A : Ty Γ r} → N.Term (backend-type A) → Tm A
from-term {Γ = Γ} t = term (N.Term.code t)
  (Checked.witness (Cert.complete-term (wellformed Γ) (N.Term.evidence t)))

from-term-at : {Γ : Con n} {A : N.Type (native Γ) (scope Γ) r}
  (B : Ty Γ r) → N.Type.code A ≡ Ty.code B → N.Term A → Tm B
from-term-at {A = A} B eq t = from-term {A = B}
  (N.convert {A = A} (backend-type B) (Inversion.beta-path
    (Witness.same-read (N.TypeEvidence.canonical (N.Type.evidence A))
      (N.TypeEvidence.canonical (type-evidence B)) eq)) t)

-- These are judgmental equalities for OPEN input and arbitrary histories.
context-history : (Γ : Old.Telescope n) .(p q : Checked.Succeeds (Old.check Γ))
  → context Γ p ≡ context Γ q
context-history Γ p q = refl

type-history : (Γ : Con n) (r : Nat) (code : T.Code n)
  .(p q : Checked.Succeeds (Cert.check-type (native Γ) (scope Γ) r code))
  → type {Γ = Γ} {r} code p ≡ type code q
type-history Γ r code p q = refl

term-history : {Γ : Con n} (A : Ty Γ r) (code : T.Code n)
  .(p q : Checked.Succeeds (Cert.check-term (backend-type A) code))
  → term {A = A} code p ≡ term code q
term-history A code p q = refl
