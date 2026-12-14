{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalTraversalProperties where

-- Whole inferred-data canonicity and reflection for the actual direct
-- traversal, including every recursively generated annotation and type.
open import PTSPrelude
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryNormalAlgebra as N
import CombinatoryNormalValues as V
import CombinatoryNormalDeclarations as D
import CombinatoryNormalTraversal as Run
import CombinatoryNativeAnnotations as Ann
import CombinatoryInferredResult as Infer
import CombinatoryMetadataUniqueness as Unique
import CombinatoryRawBracket as Erase
import CombinatorySourceEquality as Eq
import NativeTyping as Native
import NativeConfluence as Confluence
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

inferred : {Γ : Native.Context n} {Δ : C.Context n} → V.Value Γ Δ → Infer.Inferred n
inferred v = Infer.inferred (V.code v) (V.classifier v) (V.Value.rank v)

abstract
  value-unique : {Γ : Native.Context n} {Δ : C.Context n} (v w : V.Value Γ Δ)
    → Native.Beta (N.read-term (V.Value.term v)) (N.read-term (V.Value.term w)) → inferred v ≡ inferred w
  value-unique v w eq = Unique.inferred-unique refl
    (N.TermEvidence.canonical (N.Term.evidence (V.Value.term v))) (N.TermEvidence.canonical (N.Term.evidence (V.Value.term w)))
    (N.TypeEvidence.canonical (N.Type.evidence (V.Value.type v))) (N.TypeEvidence.canonical (N.Type.evidence (V.Value.type w)))
    (N.TermEvidence.proper (N.Term.evidence (V.Value.term v))) (N.TermEvidence.proper (N.Term.evidence (V.Value.term w)))
    (N.TypeEvidence.proper (N.Type.evidence (V.Value.type v))) (N.TypeEvidence.proper (N.Type.evidence (V.Value.type w)))
    (N.TermEvidence.typed (N.Term.evidence (V.Value.term v))) (N.TermEvidence.typed (N.Term.evidence (V.Value.term w)))
    (N.TypeEvidence.sorted (N.Type.evidence (V.Value.type v))) (N.TypeEvidence.sorted (N.Type.evidence (V.Value.type w))) eq

  results-unique : {Γ : Native.Context n} {Δ : C.Context n} {t u : T.Code n}
    (rt : Run.Result Γ Δ t) (ru : Run.Result Γ Δ u)
    → Native.Beta (Ann.expand t) (Ann.expand u) → Run.execute Δ t ≡ Run.execute Δ u
  results-unique rt ru eq = sym (Run.Result.computes rt)
    ∙ value-unique (Run.Result.value rt) (Run.Result.value ru)
      (Native.beta-trans (Native.beta-sym (Confluence.steps-beta (Run.Result.forward rt)))
        (Native.beta-trans eq (Confluence.steps-beta (Run.Result.forward ru))))
    ∙ Run.Result.computes ru

  results-reflect : {Γ : Native.Context n} {Δ : C.Context n} {t u : T.Code n}
    (rt : Run.Result Γ Δ t) (ru : Run.Result Γ Δ u)
    → Run.execute Δ t ≡ Run.execute Δ u → Eq._≈_ (Erase.erase t) (Erase.erase u)
  results-reflect rt ru eq = Eq.trans≈ (Run.Result.source rt)
    (Eq.trans≈ (subst (Eq._≈_ (Erase.erase (V.code (Run.Result.value rt))))
      (cong Erase.erase (cong Infer.Inferred.term (Run.Result.computes rt ∙ eq ∙ sym (Run.Result.computes ru)))) Eq.refl≈)
      (Eq.sym≈ (Run.Result.source ru)))

  beta-complete : {Γ : Native.Context n} {Δ : C.Context n} {t u : T.Code n}
    (wf : Native.WellFormed Γ) (ds : D.Declarations Γ Δ)
    → Ann.Coherent Γ t → Ann.Coherent Γ u → Native.Beta (Ann.expand t) (Ann.expand u)
    → Run.execute Δ t ≡ Run.execute Δ u
  beta-complete wf ds ct cu = results-unique (Run.complete wf ds ct) (Run.complete wf ds cu)

  reflection : {Γ : Native.Context n} {Δ : C.Context n} {t u : T.Code n}
    (wf : Native.WellFormed Γ) (ds : D.Declarations Γ Δ)
    → Ann.Coherent Γ t → Ann.Coherent Γ u → Native.Beta (Ann.expand t) (Ann.expand u)
    → Eq._≈_ (Erase.erase t) (Erase.erase u)
  reflection wf ds ct cu eq = results-reflect (Run.complete wf ds ct) (Run.complete wf ds cu)
    (beta-complete wf ds ct cu eq)
