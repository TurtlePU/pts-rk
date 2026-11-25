{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedSubstitutionSemantics where

open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import CombinatoryCheckedNormal
open import CombinatoryCheckedSubstitutions using (Sub; environment)
import CombinatoryCheckedOperations as Op
import CombinatoryCheckedConversion as Read
import CombinatoryCheckedReindexing as Action
import CombinatoryCheckedActionLaws as Laws
import CombinatoryCheckedComprehension as C
import CombinatoryCheckedCategory as Category
import CombinatoryCheckedComposition as Composition
import CombinatoryCheckedEquality as Equality
import CombinatoryNormalAlgebra as N
import CombinatoryCanonicalMetadata as Canon
import CombinatoryMetadataWitnesses as Witness
import CombinatoryMetadataEnvironments as Env
import CatalogueStages as Stage
import NativeTyping as Native
import NativeAlgebra as Algebra
import NativeValuations as V
import NativeConfluence as Confluence
import NativeInversion as Inversion
import BoundedReduction as Raw
private variable n m a r s : Nat

values : {Γ : Con n} {Δ : Con m} → Sub Γ Δ → Fin m → Raw.Raw Nat n
values σ = Env.values (environment σ)

abstract
  conversion : {Γ : Con n} {A : Ty Γ r} (B : Ty Γ s)
    (p : Native.Beta (Read.read-type A) (Read.read-type B)) (t : Tm A)
    → Read.read-term (Read.convert {A = A} B p t) ≡ Read.read-term t
  conversion B p t = Witness.same-read
    (N.TermEvidence.canonical (term-evidence (Read.convert B p t)))
    (N.TermEvidence.canonical (term-evidence t)) refl

  pair-zero : {Γ : Con n} {Δ : Con m} (A : Ty Δ r) (σ : Sub Γ Δ)
    (x : Tm (Action.reindex-type σ A)) → values (C.pair A σ x) fzero ≡ Read.read-term x
  pair-zero A σ x = Witness.same-read (environment (C.pair A σ x) fzero)
    (N.TermEvidence.canonical (term-evidence x)) refl

  pair-suc : {Γ : Con n} {Δ : Con m} (A : Ty Δ r) (σ : Sub Γ Δ)
    (x : Tm (Action.reindex-type σ A)) (i : Fin m) → values (C.pair A σ x) (fsuc i) ≡ values σ i
  pair-suc A σ x i = Witness.same-read (environment (C.pair A σ x) (fsuc i)) (environment σ i) refl

  projection : (Γ : Con n) (D : Ty Γ a) (i : Fin n)
    → values (C.projection Γ D) i ≡ Raw.var (fsuc i)
  projection Γ D i = Witness.same-read {Θ = scope (Op.extension Γ D)}
    (environment (C.projection Γ D) i) (Canon.neutral (Canon.free (fsuc i))) refl

  weakening : (Γ : Con n) (D : Ty Γ a) (A : Ty Γ r)
    → Read.read-type (Op.weaken-type Γ D A) ≡ Raw.shift (Read.read-type A)
  weakening Γ D A = Witness.same-read
    (N.TypeEvidence.canonical (type-evidence (Op.weaken-type Γ D A)))
    (N.TypeEvidence.canonical (N.Type.evidence (N.weaken-type (backend-type D) (backend-type A)))) refl
    ∙ N.weaken-type-read (backend-type D) (backend-type A)

  newest : (Γ : Con n) (A : Ty Γ a) → Read.read-term (Op.newest Γ A) ≡ Raw.var fzero
  newest Γ A = Witness.same-read {Θ = scope (Op.extension Γ A)}
    (N.TermEvidence.canonical (term-evidence (Op.newest Γ A))) (Canon.neutral (Canon.free fzero)) refl

  type-action : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) (A : Ty Δ r)
    → Native.Beta (Read.read-type (Action.reindex-type σ A)) (Raw.replace (values σ) (Read.read-type A))
  type-action σ A = Native.beta-sym (Confluence.steps-beta (Action.TypeAction.forwards σ A))

  term-action : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) {A : Ty Δ r} (t : Tm A)
    → Native.Beta (Read.read-term (Action.reindex-term σ t)) (Raw.replace (values σ) (Read.read-term t))
  term-action σ t = Native.beta-sym (Confluence.steps-beta (Action.TermAction.forwards σ t))

  weakening-law : (Γ : Con n) (D : Ty Γ a) (A : Ty Γ r)
    → Action.reindex-type (C.projection Γ D) A ≡ Op.weaken-type Γ D A
  weakening-law Γ D A = Equality.type-beta (Native.beta-trans (type-action (C.projection Γ D) A)
    (Inversion.beta-path (cong (λ σ → Raw.replace σ (Read.read-type A)) (funExt (projection Γ D))
      ∙ Algebra.replace-renaming fsuc (Read.read-type A) ∙ sym (weakening Γ D A))))

module Singleton {n a : Nat} (Γ : Con n) (A : Ty Γ a) (x : Tm A) where
  argument : Tm (Action.reindex-type (C.identity Γ) A)
  argument = Read.convert {A = A} (Action.reindex-type (C.identity Γ) A)
    (Inversion.beta-path (cong Read.read-type (sym (Laws.type-identity Γ A)))) x

  output : Sub Γ (Op.extension Γ A)
  output = C.pair A (C.identity Γ) argument

  abstract
    agrees : values output ≡ Raw.single (Read.read-term x)
    agrees = funExt λ i → Stage.fin-cases (λ i → values output i ≡ Raw.single (Read.read-term x) i) i
      (pair-zero A (C.identity Γ) argument ∙ conversion (Action.reindex-type (C.identity Γ) A)
        (Inversion.beta-path (cong Read.read-type (sym (Laws.type-identity Γ A)))) x)
      (λ j → pair-suc A (C.identity Γ) argument j ∙ Category.identity-agrees Γ j)

module Lift {n m a : Nat} {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) (A : Ty Δ a) where
  domain = Action.reindex-type σ A
  first = Composition.compose σ (C.projection Γ domain)
  argument-type : Op.weaken-type Γ domain domain ≡ Action.reindex-type first A
  argument-type = sym (weakening-law Γ domain domain) ∙ Laws.type-compose σ (C.projection Γ domain) A
  argument : Tm (Action.reindex-type first A)
  argument = Read.convert {A = Op.weaken-type Γ domain domain} (Action.reindex-type first A)
    (Inversion.beta-path (cong Read.read-type argument-type)) (Op.newest Γ domain)
  output : Sub (Op.extension Γ domain) (Op.extension Δ A)
  output = C.pair A first argument

  abstract
    agrees : (i : Fin (suc m)) → Native.Beta (values output i) (Raw.liftSubstitution (values σ) i)
    agrees i = Stage.fin-cases
      (λ i → Native.Beta (values output i) (Raw.liftSubstitution (values σ) i)) i
      (Inversion.beta-path (pair-zero A first argument ∙ conversion (Action.reindex-type first A)
        (Inversion.beta-path (cong Read.read-type argument-type)) (Op.newest Γ domain) ∙ newest Γ domain))
      (λ j → Native.beta-trans (Inversion.beta-path (pair-suc A first argument j))
        (Native.beta-trans (Category.compose-agrees σ (C.projection Γ domain) j)
          (Inversion.beta-path (cong (λ τ → Raw.replace τ (values σ j)) (funExt (projection Γ domain))
            ∙ Algebra.replace-renaming fsuc (values σ j)))))
