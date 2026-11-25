{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalInferredEvidence where

-- Certificates indexed by the complete proof-free inferred data record.
-- This allows proof-only transport onto a separately computed pure result.
open import PTSPrelude
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryInferredResult as Infer
import CombinatoryNormalAlgebra as N
import CombinatoryNormalValues as V
import CombinatoryNormalTraversal as Run
import NativeTyping as Native
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

record Evidence (Γ : Native.Context n) (Δ : C.Context n) (d : Infer.Inferred n) : Set where
  constructor evidence
  field
    classifier : N.TypeEvidence Γ Δ (Infer.Inferred.rank d) (Infer.Inferred.type d)
    subject : N.TermEvidence (N.normal-type (Infer.Inferred.type d) classifier) (Infer.Inferred.term d)

inferred : {Γ : Native.Context n} {Δ : C.Context n} → V.Value Γ Δ → Infer.Inferred n
inferred v = Infer.inferred (V.code v) (V.classifier v) (V.Value.rank v)

from-value : {Γ : Native.Context n} {Δ : C.Context n} (v : V.Value Γ Δ) → Evidence Γ Δ (inferred v)
from-value v = evidence (N.Type.evidence (V.Value.type v)) (N.Term.evidence (V.Value.term v))

from-result : {Γ : Native.Context n} {Δ : C.Context n} {t : T.Code n}
  (r : Run.Result Γ Δ t) → Evidence Γ Δ (Run.execute Δ t)
from-result {Γ = Γ} {Δ} r = subst (Evidence Γ Δ) (Run.Result.computes r) (from-value (Run.Result.value r))
