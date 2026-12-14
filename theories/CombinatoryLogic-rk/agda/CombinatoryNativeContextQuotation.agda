{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNativeContextQuotation where

-- Every original well-formed context has a canonical checked context.
-- The comparison is a proved typed identity, so original terms and their
-- annotations remain unchanged when transported into that context.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import CombinatoryCheckedNormal
import CombinatoryCheckedOperations as M
import CombinatoryCheckedVariables as Variables
import CombinatoryNormalContexts as Context
import CombinatoryNormalAlgebra as N
import CombinatoryNormalValues as V
import CombinatoryNormalDeclarations as D
import CombinatoryNativeQuotation as Q
import CatalogueStages as Stage
import NativeTyping as Native
import NativeSubstitution as NativeSub
import NativePreservation as Preservation
import NativeInversion as Inversion
import NativeConfluence as Confluence
import NativeAlgebra as Algebra
import BoundedReduction as Raw
private variable n : Nat

declarations : (Γ : Con n) → D.Declarations (native Γ) (scope Γ)
declarations Γ = record { evidence = Variables.declaration-evidence Γ ; typed = Variables.declaration-typed Γ }

record ContextWitness (Γ : Native.Context n) : Set where
  constructor witnessed
  field
    target : Con n
    identity : (i : Fin n) → Native.Typ (native target) (Raw.var i) (Native.lookup Γ i)

contextualize : {Γ : Native.Context n} → Native.WellFormed Γ → ContextWitness Γ
contextualize Native.wf-empty = witnessed M.empty (λ ())
contextualize (Native.wf-extend {Γ = Γ} {A = A} {r = r} wf hA) =
  let parent = contextualize wf
      Δ = ContextWitness.target parent
      hA′ = NativeSub.typed-identity (ContextWitness.identity parent) hA
      qa = Q.reify A (wellformed Δ) (declarations Δ) hA′
      domain = D.as-type (Q.Quoted.value qa) r (Preservation.subject-reductions (wellformed Δ) hA′ (Q.Quoted.forward qa))
      checked = from-type {Γ = Δ} domain
      child = M.extension Δ checked
      code-read = Context.read-code-correct (N.TypeEvidence.canonical (N.Type.evidence domain))
      domain-equal = Native.beta-trans (Inversion.beta-path code-read)
        (Native.beta-sym (Confluence.steps-beta (Q.Quoted.forward qa)))
  in witnessed child (λ i → Stage.fin-cases
    (λ i → Native.Typ (native child) (Raw.var i) (Native.lookup (Native.extend Γ A) i)) i
    (Native.conversion (Native.lookup-var fzero) (NativeSub.weakening hA′) (Algebra.beta-rename fsuc domain-equal))
    (λ j → NativeSub.weakening (ContextWitness.identity parent j)))

module Original {n : Nat} {Γ : Native.Context n} (wf : Native.WellFormed Γ) where
  witness = contextualize wf
  normal-context = ContextWitness.target witness

  reify : (t : Native.Term n) {T : Native.Term n} → Native.Typ Γ t T
    → Q.Quoted (native normal-context) (scope normal-context) t
  reify t h = Q.reify t (wellformed normal-context) (declarations normal-context)
    (NativeSub.typed-identity (ContextWitness.identity witness) h)
