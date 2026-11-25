{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedNativeRetraction where

-- Canonical values are actual original typed inhabitants. Quotation and
-- readback form a retraction of whole public values, not only their codes.
open import PTSPrelude
open import CombinatoryCheckedNormal
import CombinatoryCheckedValues as Values
import CombinatoryCheckedNativeQuotation as Public
import CombinatoryNativeQuotation as Q
import CombinatoryNativeContextQuotation as Context
import CombinatoryNormalAlgebra as N
import CombinatoryNormalValues as V
import CombinatoryMetadataWitnesses as Witness
import NativeTyping as Native
import NativeConfluence as Confluence
import NativeInversion as Inversion
import BoundedReduction as Raw
private variable n : Nat

backend : {Γ : Con n} → Values.Value Γ → V.Value (native Γ) (scope Γ)
backend v = V.value (Values.Value.rank v) (backend-type (Values.Value.type v)) (backend-term (Values.Value.term v))

read : {Γ : Con n} → Values.Value Γ → Native.Term n
read v = N.read-term (V.Value.term (backend v))

read-type : {Γ : Con n} → Values.Value Γ → Native.Term n
read-type v = N.read-type (V.Value.type (backend v))

typed : {Γ : Con n} (v : Values.Value Γ) → Native.Typ (native Γ) (read v) (read-type v)
typed v = N.TermEvidence.typed (term-evidence (Values.Value.term v))

witness : {Γ : Con n} (v : Values.Value Γ) → Q.Quoted (native Γ) (scope Γ) (read v)
witness v = Q.quoted (backend v) Raw.done

pack-witness : (Γ : Con n) (v : Values.Value Γ) → Public.pack Γ (witness v) ≡ v
pack-witness Γ v = refl

read-pack : (Γ : Con n) {t : Native.Term n} (q : Q.Quoted (native Γ) (scope Γ) t)
  → read (Public.pack Γ q) ≡ N.read-term (V.Value.term (Q.Quoted.value q))
read-pack Γ q = Witness.same-read
  (N.TermEvidence.canonical (term-evidence (Values.Value.term (Public.pack Γ q))))
  (N.TermEvidence.canonical (N.Term.evidence (V.Value.term (Q.Quoted.value q)))) refl

normalize : (Γ : Con n) (t : Native.Term n) {A : Native.Term n}
  → Native.Typ (native Γ) t A → Values.Value Γ
normalize Γ t h = Public.pack Γ (Q.reify t (wellformed Γ) (Context.declarations Γ) h)

sound : (Γ : Con n) (t : Native.Term n) {A : Native.Term n} (h : Native.Typ (native Γ) t A)
  → Raw.Steps t (read (normalize Γ t h))
sound Γ t h = subst (Raw.Steps t) (sym (read-pack Γ q)) (Q.Quoted.forward q)
  where q = Q.reify t (wellformed Γ) (Context.declarations Γ) h

retraction : (Γ : Con n) (v : Values.Value Γ) → normalize Γ (read v) (typed v) ≡ v
retraction Γ v = Public.complete Γ (Q.reify (read v) (wellformed Γ) (Context.declarations Γ) (typed v))
  (witness v) Native.beta-refl ∙ pack-witness Γ v

complete : (Γ : Con n) {t u A B : Native.Term n}
  (ht : Native.Typ (native Γ) t A) (hu : Native.Typ (native Γ) u B)
  → Native.Beta t u → normalize Γ t ht ≡ normalize Γ u hu
complete Γ {t} {u} ht hu = Public.complete Γ
  (Q.reify t (wellformed Γ) (Context.declarations Γ) ht)
  (Q.reify u (wellformed Γ) (Context.declarations Γ) hu)

reflect : (Γ : Con n) {t u A B : Native.Term n}
  (ht : Native.Typ (native Γ) t A) (hu : Native.Typ (native Γ) u B)
  → normalize Γ t ht ≡ normalize Γ u hu → Native.Beta t u
reflect Γ {t} {u} ht hu = Public.reflect Γ
  (Q.reify t (wellformed Γ) (Context.declarations Γ) ht)
  (Q.reify u (wellformed Γ) (Context.declarations Γ) hu)
