{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedComprehension where

open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Unit using (tt)
open import CombinatoryCheckedNormal
open import CombinatoryCheckedSubstitutions using (Sub; construct; environment; proper; typed)
open import CombinatoryCheckedReindexing using (reindex-type)
import CombinatoryCheckedReindexing as Action
import CombinatoryCheckedSubstitutions as S
import CombinatoryCheckedOperations as M
import CombinatoryNormalAlgebra as N
import CombinatoryNormalContexts as Context
import CombinatoryCanonicalMetadata as Canon
import CombinatoryMetadataTyping as Meta
import CombinatoryMetadataWitnesses as Witness
import CombinatoryMetadataEnvironments as Env
import CombinatoryAnnotatedCode as A
import CatalogueStages as Stage
import NativeTyping as Native
import NativeSubstitution as NativeSub
import NativeValuations as V
import NativeInversion as Inversion
import NativeConfluence as Confluence
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable m n r : Nat

valuation : {Γ : Con n} {Δ : Con m} → Sub Γ Δ → V.Valuation (native Δ) (native Γ)
valuation σ = V.valuation (Env.values (environment σ)) (typed σ)

identity : (Γ : Con n) → Sub Γ Γ
identity Γ = construct Γ Γ T.var (λ i → Canon.neutral (Canon.free i)) (λ _ → tt)
  (V.images-typed (V.identity (native Γ)))

empty : (Γ : Con n) → Sub Γ M.empty
empty Γ = construct Γ M.empty (λ ()) (λ ()) (λ ()) (λ ())

projection : (Γ : Con n) (A : Ty Γ r) → Sub (M.extension Γ A) Γ
projection Γ A = construct (M.extension Γ A) Γ (λ i → T.var (fsuc i))
  (λ i → Canon.neutral (Canon.free (fsuc i))) (λ _ → tt)
  (V.images-typed (V.projection (native Γ) (Context.read-code (Ty.code A))))

module Pair {n m r : Nat} {Γ : Con n} {Δ : Con m}
  (A : Ty Δ r) (σ : Sub Γ Δ) (x : Tm (reindex-type σ A)) where
  images : Fin (suc m) → T.Code n
  images i = Stage.fin-cases (λ _ → T.Code n) i (Tm.code x) (S.Sub.images σ)

  env : Env.Environment (scope Γ) images
  env i = Stage.fin-cases (λ i → Canon.Canonical (scope Γ) (images i)) i
    (N.TermEvidence.canonical (term-evidence x)) (environment σ)

  metadata : Env.Proper (native Γ) env
  metadata i = Stage.fin-cases (λ i → Meta.Proper (native Γ) (env i)) i
    (N.TermEvidence.proper (term-evidence x)) (proper σ)

  private
    declaration = Context.read-code (Ty.code A)
    read-agrees = Context.read-code-correct (N.TypeEvidence.canonical (type-evidence A))
    domain-typed : Native.Typ (native Γ) (Raw.replace (Env.values (environment σ)) declaration) (Raw.U r)
    domain-typed = NativeSub.typed-replace (typed σ)
      (subst (λ t → Native.Typ (native Δ) t (Raw.U r)) (sym read-agrees) (N.TypeEvidence.sorted (type-evidence A)))
    argument : Native.Typ (native Γ) (N.read-term (backend-term x))
      (Raw.replace (Env.values (environment σ)) declaration)
    argument = Native.conversion (N.TermEvidence.typed (term-evidence x)) domain-typed
      (Native.beta-trans (Native.beta-sym (Confluence.steps-beta (Action.TypeAction.forwards σ A)))
        (Inversion.beta-path (cong (Raw.replace (Env.values (environment σ))) (sym read-agrees))))
    native-pair = V.extend-valuation {A = declaration} (valuation σ) (N.read-term (backend-term x)) argument
    values-agree : Env.values env ≡ V.images native-pair
    values-agree = funExt λ i → Stage.fin-cases
      (λ i → Env.values env i ≡ V.images native-pair i) i refl (λ j → refl)

  output : Sub Γ (M.extension Δ A)
  output = construct Γ (M.extension Δ A) images env metadata
    (subst (NativeSub.TypedSub (native (M.extension Δ A)) (native Γ)) (sym values-agree) (V.images-typed native-pair))

pair : {Γ : Con n} {Δ : Con m} (A : Ty Δ r) (σ : Sub Γ Δ)
  → Tm (reindex-type σ A) → Sub Γ (M.extension Δ A)
pair = Pair.output

first : {Γ : Con n} {Δ : Con m} (A : Ty Δ r) → Sub Γ (M.extension Δ A) → Sub Γ Δ
first {Γ = Γ} {Δ} A σ = construct Γ Δ (λ i → S.Sub.images σ (fsuc i))
  (λ i → environment σ (fsuc i)) (λ i → proper σ (fsuc i))
  (V.images-typed (V.restrict {A = Context.read-code (Ty.code A)} (valuation σ)))

second : {Γ : Con n} {Δ : Con m} (A : Ty Δ r) (σ : Sub Γ (M.extension Δ A))
  → Tm (reindex-type (first A σ) A)
second {Γ = Γ} {Δ} A σ = from-term {Γ = Γ} {A = reindex-type (first A σ) A}
  (N.normal-term (S.Sub.images σ fzero)
    (N.term-evidence (environment σ fzero) (proper σ fzero)
      (Native.conversion head-typed (N.TypeEvidence.sorted (type-evidence (reindex-type (first A σ) A))) eq)))
  where
  declaration = Context.read-code (Ty.code A)
  raw-first = V.restrict {A = declaration} (valuation σ)
  read-agrees = Context.read-code-correct (N.TypeEvidence.canonical (type-evidence A))
  env-agrees : V.images raw-first ≡ Env.values (environment (first A σ))
  env-agrees = funExt λ i → Witness.same-read (environment σ (fsuc i))
    (environment (first A σ) i) refl
  head-typed = V.last-typed {A = declaration} (valuation σ)
  eq = Native.beta-trans (Inversion.beta-path (cong₂ Raw.replace env-agrees read-agrees))
    (Confluence.steps-beta (Action.TypeAction.forwards (first A σ) A))
