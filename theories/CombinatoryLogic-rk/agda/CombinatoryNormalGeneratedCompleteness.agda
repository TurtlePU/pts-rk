{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalGeneratedCompleteness where

-- Every proper canonical original inhabitant has an independent generated
-- derivation. We quote its normal readback and identify complete code data;
-- no typing is recovered from a backwards reduction of an expansion.
open import PTSPrelude
import CombinatoryNormalDeduction as G
import CombinatoryNormalDeductionSound as Sound
import CombinatoryGeneratedQuotation as Q
import CombinatoryNormalContextData as Data
import CombinatoryNormalContexts as Context
import CombinatoryNormalAlgebra as N
import CombinatoryNormalValues as V
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalMetadata as Canon
import CombinatoryCanonicalInputs as Inputs
import CombinatoryMetadataTyping as Meta
import CombinatoryMetadataUniqueness as Unique
import DependentStrongImages as Strong
import NativeTyping as Native
import NativeInversion as Inversion
import NativePreservation as Preservation
import NativeConfluence as Confluence
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n r : Nat
private variable Γ : Data.Telescope n
private variable D t : T.Code n

private
  code-equal : {Ξ : Native.Context n} {Δ : C.Context n} {t u : T.Code n}
    (p : Canon.Canonical Δ t) (q : Canon.Canonical Δ u)
    → Meta.Proper Ξ p → Meta.Proper Ξ q → Native.Beta (Meta.read p) (Meta.read q) → t ≡ u
  code-equal p q hp hq eq = Unique.unique refl p q hp hq
    (Confluence.normal-beta-unique (Strong.readback-normal (Inputs.strong (Canon.normal p)))
      (Strong.readback-normal (Inputs.strong (Canon.normal q))) eq)

form : G.Good Γ → N.TypeEvidence (Context.decode Γ) (Data.declarations Γ) r D → G.Form Γ r D
form {Γ = Γ} {r = r} wf p = subst (G.Form Γ r) code-agrees (Q.Sorted.form wf quoted r (N.TypeEvidence.sorted p))
  where
  quoted = Q.reify wf (Meta.read (N.TypeEvidence.canonical p)) (N.TypeEvidence.sorted p)
  value = Q.Quoted.value quoted
  subject = N.Term.evidence (V.Value.term value)
  code-agrees = code-equal (N.TermEvidence.canonical subject) (N.TypeEvidence.canonical p)
    (N.TermEvidence.proper subject) (N.TypeEvidence.proper p)
    (Native.beta-sym (Confluence.steps-beta (Q.Quoted.forward quoted)))

term : G.Good Γ → (A : N.Type (Context.decode Γ) (Data.declarations Γ) r) → (t : N.Term A)
  → G.Has Γ r (N.Type.code A) (N.Term.code t)
term {Γ = Γ} {r = r} wf A t = subst (G.Has Γ r (N.Type.code A)) subject-agrees
  (G.conversion (Q.Quoted.generated quoted) (form wf (N.Type.evidence A)) classifier-agrees)
  where
  quoted = Q.reify wf (N.read-term t) (N.TermEvidence.typed (N.Term.evidence t))
  value = Q.Quoted.value quoted
  subject = N.Term.evidence (V.Value.term value)
  classifier = N.Type.evidence (V.Value.type value)
  subject-agrees = code-equal (N.TermEvidence.canonical subject) (N.TermEvidence.canonical (N.Term.evidence t))
    (N.TermEvidence.proper subject) (N.TermEvidence.proper (N.Term.evidence t))
    (Native.beta-sym (Confluence.steps-beta (Q.Quoted.forward quoted)))
  classifier-agrees = code-equal (N.TypeEvidence.canonical classifier) (N.TypeEvidence.canonical (N.Type.evidence A))
    (N.TypeEvidence.proper classifier) (N.TypeEvidence.proper (N.Type.evidence A))
    (Inversion.uniqueness (N.TermEvidence.typed subject)
      (Preservation.subject-reductions (Context.wellformed (Sound.context wf))
        (N.TermEvidence.typed (N.Term.evidence t)) (Q.Quoted.forward quoted)))

context : Context.Evidence Γ → G.Good Γ
context {Γ = Data.empty} e = G.empty
context {Γ = Data.extend Γ r D} (e , p) = G.extend (context e) (form (context e) p)
