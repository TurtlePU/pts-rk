{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryGeneratedEquivalence where

-- The independent generated carriers and the canonical checked carriers
-- have identical data. Original checks recover relevant semantic evidence;
-- no native certificate is a constructor premise of the generated system.
open import PTSPrelude
import CombinatoryGeneratedNormal as G
import CombinatoryNormalDeduction as Source
import CombinatoryNormalDeductionSound as Sound
import CombinatoryNormalGeneratedCompleteness as Complete
import CombinatoryNormalContextData as Data
import CombinatoryNormalContexts as Context
import CombinatoryNormalAlgebra as N
import CombinatoryNormalCertificates as Cert
import CombinatoryMetadataWitnesses as Witness
import CombinatoryChecked as Check
import CombinatoryCheckedNormal as K
import CombinatoryCheckedValues as V
import CombinatoryAnnotatedCode as A
import NativeInversion as Inversion
private module T = A.Syntax A.CatalogueAtom
private variable n r : Nat

context : G.Con n → K.Con n
context (G.context Γ wf) = K.context Γ (Check.witness (Context.complete (Sound.context wf)))
from-context : K.Con n → G.Con n
from-context Γ = G.context (K.Con.telescope Γ) (Complete.context (K.context-evidence Γ))

context-section : (Γ : G.Con n) → from-context (context Γ) ≡ Γ
context-section Γ = refl
context-retraction : (Γ : K.Con n) → context (from-context Γ) ≡ Γ
context-retraction Γ = refl

type : {Γ : G.Con n} → G.Ty Γ r → K.Ty (context Γ) r
type {Γ = Γ} (G.normal-type A p) = K.type A (Check.witness
  (Cert.complete-type (K.wellformed (context Γ)) (Sound.form (K.context-evidence (context Γ)) p)))
from-type : {Γ : K.Con n} → K.Ty Γ r → G.Ty (from-context Γ) r
from-type {Γ = Γ} A = G.normal-type (K.Ty.code A)
  (Complete.form (Complete.context (K.context-evidence Γ)) (K.type-evidence A))

type-section : {Γ : G.Con n} (A : G.Ty Γ r) → from-type (type A) ≡ A
type-section A = refl
type-retraction : {Γ : K.Con n} (A : K.Ty Γ r) → type (from-type A) ≡ A
type-retraction A = refl

private
  certificate : {Γ : Data.Telescope n} {A t : T.Code n}
    (e : Context.Evidence Γ) → Source.Has Γ r A t
    → (B : N.Type (Context.decode Γ) (Data.declarations Γ) r) → A ≡ N.Type.code B → N.TermEvidence B t
  certificate {A = A} {t} e p B eq = N.Term.evidence (N.convert
    {A = N.normal-type A (Sound.Meaning.classifier h)} B
    (Inversion.beta-path (Witness.same-read (N.TypeEvidence.canonical (Sound.Meaning.classifier h))
      (N.TypeEvidence.canonical (N.Type.evidence B)) eq)) (N.normal-term t (Sound.Meaning.subject h)))
    where h = Sound.has e p

term : {Γ : G.Con n} {A : G.Ty Γ r} → G.Tm A → K.Tm (type A)
term {Γ = Γ} {A} (G.normal-term t p) = K.term t (Check.witness
  (Cert.complete-term (K.wellformed (context Γ))
    (certificate (K.context-evidence (context Γ)) p (K.backend-type (type A)) refl)))
from-term : {Γ : K.Con n} {A : K.Ty Γ r} → K.Tm A → G.Tm (from-type A)
from-term {Γ = Γ} {A} t = G.normal-term (K.Tm.code t)
  (Complete.term (Complete.context (K.context-evidence Γ)) (K.backend-type A) (K.backend-term t))

term-section : {Γ : G.Con n} {A : G.Ty Γ r} (t : G.Tm A) → from-term (term t) ≡ t
term-section t = refl
term-retraction : {Γ : K.Con n} {A : K.Ty Γ r} (t : K.Tm A) → term (from-term t) ≡ t
term-retraction t = refl

value : {Γ : G.Con n} → G.Value Γ → V.Value (context Γ)
value v = V.value (G.Value.rank v) (type (G.Value.type v)) (term (G.Value.term v))
from-value : {Γ : K.Con n} → V.Value Γ → G.Value (from-context Γ)
from-value v = G.value (V.Value.rank v) (from-type (V.Value.type v)) (from-term (V.Value.term v))

value-section : {Γ : G.Con n} (v : G.Value Γ) → from-value (value v) ≡ v
value-section v = refl
value-retraction : {Γ : K.Con n} (v : V.Value Γ) → value (from-value v) ≡ v
value-retraction v = refl
