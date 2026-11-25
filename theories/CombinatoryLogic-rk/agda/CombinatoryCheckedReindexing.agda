{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedReindexing where

-- General simultaneous substitution uses only the source telescope's numeric
-- budget and the existing direct hereditary code operation. Evidence and
-- source equations are established separately for those literal outputs.
open import PTSPrelude
open import CombinatoryCheckedNormal
open import CombinatoryCheckedSubstitutions using (Sub; environment; proper; typed)
import CombinatoryCheckedSubstitutions as S
import CombinatoryNormalAlgebra as N
import CombinatoryNormalContextRanks as Ranks
import CombinatoryMetadataEnvironments as Env
import CombinatoryMetadataHereditary as H
import CombinatoryMetadataDerivation as Correct
import CombinatoryMetadataTyping as Meta
import CombinatoryMetadataWitnesses as Witness
import CombinatoryAnnotatedCode as A
import CombinatoryPrefixReannotation as Prefix
import CombinatorySourceComputationLaws as Laws
import CombinatorySourceEquality as Eq
import CombinatoryRawBracket as Erase
import NativeTyping as Native
import NativeSubstitution as NativeSub
import NativeConfluence as Confluence
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable m n r : Nat

budget : Con m → Nat
budget Δ = Ranks.budget (Con.telescope Δ)

bounded : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ)
  → Env.Bounded (native Γ) (budget Δ) (environment σ)
bounded {Γ = Γ} {Δ} σ = Ranks.environment-bound (backend-context Δ) (backend-context Γ)
  (environment σ) (typed σ)

module TypeAction {n m r : Nat} {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) (A : Ty Δ r) where
  run = H.hereditary (budget Δ) (scope Γ) (S.Sub.images σ) (Ty.code A)
  code = Prefix.extract (T.universe zero) run

  private
    result = Correct.total (budget Δ) (scope Γ) (environment σ)
      (N.TypeEvidence.canonical (type-evidence A)) (wellformed Γ)
      (N.TypeEvidence.proper (type-evidence A)) (proper σ) (bounded σ) (typed σ)
      (N.TypeEvidence.sorted (type-evidence A))
    code-agrees : code ≡ Correct.Evaluated.output result
    code-agrees = cong (Prefix.extract (T.universe zero)) (Correct.Evaluated.computes result)
    result-evidence : N.TypeEvidence (native Γ) (scope Γ) r (Correct.Evaluated.output result)
    result-evidence = N.type-evidence (Correct.Evaluated.canonical result) (Correct.Evaluated.metadata result)
      (Correct.typed (wellformed Γ) (NativeSub.typed-replace (typed σ) (N.TypeEvidence.sorted (type-evidence A))) result)

  abstract
    evidence : N.TypeEvidence (native Γ) (scope Γ) r code
    evidence = subst (N.TypeEvidence (native Γ) (scope Γ) r) (sym code-agrees) result-evidence

  output : Ty Γ r
  output = from-type {Γ = Γ} (N.normal-type code evidence)

  abstract
    forwards : Raw.Steps (Raw.replace (Env.values (environment σ)) (N.read-type (backend-type A)))
      (N.read-type (backend-type output))
    forwards = subst (Raw.Steps _)
      (Witness.same-read (Correct.Evaluated.canonical result)
        (N.TypeEvidence.canonical (type-evidence output)) (sym code-agrees)) (Correct.Evaluated.reduces result)

    source : Eq._≈_ (Laws.replace-code (S.Sub.images σ) (Ty.code A)) (Erase.erase (Ty.code output))
    source = subst (λ t → Eq._≈_ (Laws.replace-code (S.Sub.images σ) (Ty.code A)) (Erase.erase t))
      (sym code-agrees) (Correct.Evaluated.equation result)

reindex-type : {Γ : Con n} {Δ : Con m} → Sub Γ Δ → Ty Δ r → Ty Γ r
reindex-type = TypeAction.output

module TermAction {n m r : Nat} {Γ : Con n} {Δ : Con m}
  (σ : Sub Γ Δ) {A : Ty Δ r} (t : Tm A) where
  run = H.hereditary (budget Δ) (scope Γ) (S.Sub.images σ) (Tm.code t)
  code = Prefix.extract (T.universe zero) run

  private
    result = Correct.total (budget Δ) (scope Γ) (environment σ)
      (N.TermEvidence.canonical (term-evidence t)) (wellformed Γ)
      (N.TermEvidence.proper (term-evidence t)) (proper σ) (bounded σ) (typed σ)
      (N.TermEvidence.typed (term-evidence t))
    code-agrees : code ≡ Correct.Evaluated.output result
    code-agrees = cong (Prefix.extract (T.universe zero)) (Correct.Evaluated.computes result)
    result-evidence : N.TermEvidence (backend-type (reindex-type σ A)) (Correct.Evaluated.output result)
    result-evidence = N.term-evidence (Correct.Evaluated.canonical result) (Correct.Evaluated.metadata result)
      (Native.conversion
        (Correct.typed (wellformed Γ) (NativeSub.typed-replace (typed σ) (N.TermEvidence.typed (term-evidence t))) result)
        (N.TypeEvidence.sorted (type-evidence (reindex-type σ A)))
        (Confluence.steps-beta (TypeAction.forwards σ A)))

  abstract
    evidence : N.TermEvidence (backend-type (reindex-type σ A)) code
    evidence = subst (N.TermEvidence (backend-type (reindex-type σ A))) (sym code-agrees) result-evidence

  output : Tm (reindex-type σ A)
  output = from-term {Γ = Γ} {A = reindex-type σ A} (N.normal-term code evidence)

  abstract
    forwards : Raw.Steps (Raw.replace (Env.values (environment σ)) (N.read-term (backend-term t)))
      (N.read-term (backend-term output))
    forwards = subst (Raw.Steps _)
      (Witness.same-read (Correct.Evaluated.canonical result)
        (N.TermEvidence.canonical (term-evidence output)) (sym code-agrees)) (Correct.Evaluated.reduces result)

    source : Eq._≈_ (Laws.replace-code (S.Sub.images σ) (Tm.code t)) (Erase.erase (Tm.code output))
    source = subst (λ u → Eq._≈_ (Laws.replace-code (S.Sub.images σ) (Tm.code t)) (Erase.erase u))
      (sym code-agrees) (Correct.Evaluated.equation result)

reindex-term : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) {A : Ty Δ r} → Tm A → Tm (reindex-type σ A)
reindex-term = TermAction.output
