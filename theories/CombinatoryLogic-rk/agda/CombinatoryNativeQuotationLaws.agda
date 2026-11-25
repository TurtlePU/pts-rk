{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNativeQuotationLaws where

-- Full original beta determines the whole normal subject/classifier/rank
-- data of any two quotation witnesses; conversely subject-code equality
-- already reflects original beta. No choice of typing history is involved.
open import PTSPrelude
import CombinatoryNativeQuotation as Q
import CombinatoryNormalAlgebra as N
import CombinatoryNormalValues as V
import CombinatoryInferredResult as Infer
import CombinatoryMetadataUniqueness as Unique
import CombinatoryMetadataWitnesses as Witness
import CombinatoryAnnotatedBracket as C
import NativeTyping as Native
import NativeConfluence as Confluence
import NativeInversion as Inversion
private variable n : Nat

result-data : {Γ : Native.Context n} {Δ : C.Context n} {t : Native.Term n}
  → Q.Quoted Γ Δ t → Infer.Inferred n
result-data q = Infer.inferred (V.code v) (V.classifier v) (V.Value.rank v)
  where v = Q.Quoted.value q

complete : {Γ : Native.Context n} {Δ : C.Context n} {t u : Native.Term n}
  (q : Q.Quoted Γ Δ t) (r : Q.Quoted Γ Δ u)
  → Native.Beta t u → result-data q ≡ result-data r
complete q r eq = Unique.inferred-unique refl
  (N.TermEvidence.canonical et) (N.TermEvidence.canonical eu)
  (N.TypeEvidence.canonical eA) (N.TypeEvidence.canonical eB)
  (N.TermEvidence.proper et) (N.TermEvidence.proper eu)
  (N.TypeEvidence.proper eA) (N.TypeEvidence.proper eB)
  (N.TermEvidence.typed et) (N.TermEvidence.typed eu)
  (N.TypeEvidence.sorted eA) (N.TypeEvidence.sorted eB)
  (Native.beta-trans (Native.beta-sym (Confluence.steps-beta (Q.Quoted.forward q)))
    (Native.beta-trans eq (Confluence.steps-beta (Q.Quoted.forward r))))
  where
  v = Q.Quoted.value q
  w = Q.Quoted.value r
  et = N.Term.evidence (V.Value.term v)
  eu = N.Term.evidence (V.Value.term w)
  eA = N.Type.evidence (V.Value.type v)
  eB = N.Type.evidence (V.Value.type w)

reflect : {Γ : Native.Context n} {Δ : C.Context n} {t u : Native.Term n}
  (q : Q.Quoted Γ Δ t) (r : Q.Quoted Γ Δ u)
  → V.code (Q.Quoted.value q) ≡ V.code (Q.Quoted.value r) → Native.Beta t u
reflect q r eq = Native.beta-trans (Confluence.steps-beta (Q.Quoted.forward q))
  (Native.beta-trans (Inversion.beta-path (Witness.same-read
    (N.TermEvidence.canonical (N.Term.evidence (V.Value.term (Q.Quoted.value q))))
    (N.TermEvidence.canonical (N.Term.evidence (V.Value.term (Q.Quoted.value r)))) eq))
    (Native.beta-sym (Confluence.steps-beta (Q.Quoted.forward r))))
