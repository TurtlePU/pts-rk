{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalDeductionSound where

-- Fundamental interpretation of the independent generated rules. The
-- original context evidence supplied to the auxiliary induction is itself
-- constructed from Good below; no original term-typing premise is assumed.
open import PTSPrelude
open import Cubical.Data.Unit using (tt)
import CombinatoryNormalDeduction as G
import CombinatoryNormalContextData as Data
import CombinatoryNormalContexts as Context
import CombinatoryNormalAlgebra as N
import CombinatoryNormalContextOperations as Op
import CombinatoryNormalProductParts as Parts
import CombinatoryCheckedNormal as Checked
import CombinatoryCheckedVariables as Variables
import CombinatoryCanonicalMetadata as Canon
import CombinatoryMetadataTyping as Meta
import CombinatoryMetadataWitnesses as Witness
import CombinatoryAnnotatedCode as A
import NativeTyping as Native
import NativeInversion as Inversion
private module T = A.Syntax A.CatalogueAtom
private variable n a b r s : Nat
private variable Γ : Data.Telescope n
private variable D A B t : T.Code n

record Meaning (Γ : Data.Telescope n) (r : Nat) (A t : T.Code n) : Set where
  constructor meaning
  field
    classifier : N.TypeEvidence (Context.decode Γ) (Data.declarations Γ) r A
    subject : N.TermEvidence (N.normal-type A classifier) t

private
  type-of : Meaning Γ r A t → N.Type (Context.decode Γ) (Data.declarations Γ) r
  type-of {A = A} h = N.normal-type A (Meaning.classifier h)
  term-of : (h : Meaning Γ r A t) → N.Term (type-of h)
  term-of {t = t} h = N.normal-term t (Meaning.subject h)

  pack : (D : N.Type (Context.decode Γ) (Data.declarations Γ) r) (u : N.Term D)
    → Meaning Γ r (N.Type.code D) (N.Term.code u)
  pack D u = meaning (N.Type.evidence D) (N.Term.evidence u)

  at : (D : N.Type (Context.decode Γ) (Data.declarations Γ) s) (h : Meaning Γ r A t)
    → A ≡ N.Type.code D → N.Term D
  at D h eq = N.convert {A = type-of h} D
    (Inversion.beta-path (Witness.same-read (N.TypeEvidence.canonical (Meaning.classifier h))
      (N.TypeEvidence.canonical (N.Type.evidence D)) eq)) (term-of h)

mutual
  form : (e : Context.Evidence Γ) → G.Form Γ r D
    → N.TypeEvidence (Context.decode Γ) (Data.declarations Γ) r D
  form e (G.universe i) = N.Type.evidence (N.universe i)
  form e (G.decode {r = r} h) = N.Type.evidence (N.as-type r (at (N.universe r) (has e h) refl))
  form e (G.classifier h) = Meaning.classifier (has e h)
  form {Γ = Γ} e (G.product {D = D} {B = B} d q) = N.Type.evidence (N.product domain family)
    where
    pd = form e d
    domain = N.normal-type D pd
    family = Op.type-at (Context.context Γ e) domain (N.normal-type B (form (e , pd) q))
  form {Γ = Γ} e (G.instantiate {D = D} {B = B} d q x) = N.Type.evidence
    (N.instantiate (Context.wellformed e) domain family (at domain (has e x) refl))
    where
    pd = form e d
    domain = N.normal-type D pd
    family = Op.type-at (Context.context Γ e) domain (N.normal-type B (form (e , pd) q))
  form {Γ = Data.extend Γ a D} (e , _) (G.weaken {A = A} d p) = N.Type.evidence
    (Op.weaken-type (Context.context Γ e) (N.normal-type D (form e d)) (N.normal-type A (form e p)))
  form e (G.domain p eq) = Parts.Parts.domain (Parts.inspect (N.TypeEvidence.canonical pe) (N.TypeEvidence.proper pe) eq)
    where pe = form e p
  form {Γ = Data.extend Γ a D} (e , _) (G.family p eq) = N.Type.evidence
    (Op.type-along (sym (Context.extension-native (Context.context Γ e) domain)) family)
    where
    pe = form e p
    parts = Parts.inspect (N.TypeEvidence.canonical pe) (N.TypeEvidence.proper pe) eq
    domain = N.normal-type D (Parts.Parts.domain parts)
    family = N.normal-type _ (Parts.Parts.family parts)

  has : (e : Context.Evidence Γ) → G.Has Γ r A t → Meaning Γ r A t
  has e (G.code {r = r} {A = A} p) = pack (N.universe r) (N.as-term (N.normal-type A (form e p)))
  has {Γ = Γ} e (G.lookup i) = meaning (Variables.declaration-evidence checked i)
    (N.term-evidence (Canon.neutral (Canon.free i)) tt (Variables.declaration-typed checked i))
    where checked = Checked.from-context (Context.context Γ e)
  has {Γ = Γ} e (G.function {D = D} {B = B} d q t) = pack (N.product domain family)
    (N.function domain (Op.term-at (Context.context Γ e) domain {B = codomain} (at codomain (has (e , pd) t) refl)))
    where
    pd = form e d
    domain = N.normal-type D pd
    codomain = N.normal-type B (form (e , pd) q)
    family = Op.type-at (Context.context Γ e) domain codomain
  has {Γ = Γ} e (G.application {D = D} {B = B} d q f x) = pack (N.instantiate (Context.wellformed e) domain family argument)
    (N.application (Context.wellformed e) domain family (at (N.product domain family) (has e f) refl) argument)
    where
    pd = form e d
    domain = N.normal-type D pd
    family = Op.type-at (Context.context Γ e) domain (N.normal-type B (form (e , pd) q))
    argument = at domain (has e x) refl
  has {Γ = Data.extend Γ a D} (e , _) (G.weaken d h) = pack
    (Op.weaken-type (Context.context Γ e) domain (type-of old))
    (Op.weaken-term (Context.context Γ e) domain (term-of old))
    where
    domain = N.normal-type D (form e d)
    old = has e h
  has e (G.conversion {B = B} h p eq) = pack target (at target (has e h) eq)
    where target = N.normal-type B (form e p)

context : G.Good Γ → Context.Evidence Γ
context G.empty = tt
context (G.extend wf p) = context wf , form (context wf) p

form-sound : G.Good Γ → G.Form Γ r D → N.TypeEvidence (Context.decode Γ) (Data.declarations Γ) r D
form-sound wf = form (context wf)

term-sound : G.Good Γ → G.Has Γ r A t → Meaning Γ r A t
term-sound wf = has (context wf)
