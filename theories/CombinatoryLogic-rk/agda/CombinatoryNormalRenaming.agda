{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalRenaming where

-- Contextual renaming of intrinsic normal constructors. Only the finite map
-- enters the executable code; the square and native typing certify it.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Foundations.Prelude using (subst2)
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryPureRenaming as Pure
import CombinatoryCanonicalMetadataRenaming as R
import CombinatoryMetadataTypingRenaming as P
import CombinatoryNormalAlgebra as N
import NativeTyping as Native
import NativeSubstitution as Sub
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable m n a r : Nat

record Renaming (Γ : Native.Context m) (Δ : C.Context m)
  (Γ′ : Native.Context n) (Δ′ : C.Context n) : Set where
  constructor context-map
  field
    map : Fin m → Fin n
    square : R.Square Δ Δ′ map
    typed : Sub.TypedRen Γ Γ′ map

module Along {Γ : Native.Context m} {Δ : C.Context m}
  {Γ′ : Native.Context n} {Δ′ : C.Context n} (ρ : Renaming Γ Δ Γ′ Δ′) where
  open Renaming ρ
  abstract
    type-evidence : (D : N.Type Γ Δ r) → N.TypeEvidence Γ′ Δ′ r (T.rename map (N.Type.code D))
    type-evidence {r = r} D = N.type-evidence (R.rename Δ Δ′ map square (N.TypeEvidence.canonical (N.Type.evidence D)))
      (P.preserve Δ Δ′ map square typed (N.TypeEvidence.canonical (N.Type.evidence D))
        (N.TypeEvidence.proper (N.Type.evidence D)))
      (subst (λ D → Native.Typ Γ′ D (Raw.U r))
        (sym (R.readback-renaming Δ Δ′ map square (N.TypeEvidence.canonical (N.Type.evidence D))))
        (Sub.typed-renaming typed (N.TypeEvidence.sorted (N.Type.evidence D))))

  type : N.Type Γ Δ r → N.Type Γ′ Δ′ r
  type D = N.normal-type (T.rename map (N.Type.code D)) (type-evidence D)

  abstract
    read-type : (D : N.Type Γ Δ r) → N.read-type (type D) ≡ Raw.rename map (N.read-type D)
    read-type D = R.readback-renaming Δ Δ′ map square (N.TypeEvidence.canonical (N.Type.evidence D))

    term-evidence : {D : N.Type Γ Δ r} (t : N.Term D) → N.TermEvidence (type D) (T.rename map (N.Term.code t))
    term-evidence {D = D} t = N.term-evidence (R.rename Δ Δ′ map square (N.TermEvidence.canonical (N.Term.evidence t)))
      (P.preserve Δ Δ′ map square typed (N.TermEvidence.canonical (N.Term.evidence t))
        (N.TermEvidence.proper (N.Term.evidence t)))
      (subst2 (Native.Typ Γ′)
        (sym (R.readback-renaming Δ Δ′ map square (N.TermEvidence.canonical (N.Term.evidence t)))) (sym (read-type D))
        (Sub.typed-renaming typed (N.TermEvidence.typed (N.Term.evidence t))))

  term : {D : N.Type Γ Δ r} → N.Term D → N.Term (type D)
  term t = N.normal-term (T.rename map (N.Term.code t)) (term-evidence t)

  abstract
    read-term : {D : N.Type Γ Δ r} (t : N.Term D)
      → N.read-term (term t) ≡ Raw.rename map (N.read-term t)
    read-term t = R.readback-renaming Δ Δ′ map square (N.TermEvidence.canonical (N.Term.evidence t))

  lift : (D : N.Type Γ Δ a) → Renaming (N.native-extension D) (N.code-extension D)
    (N.native-extension (type D)) (N.code-extension (type D))
  lift {a = a} D = context-map (Pure.lift map) (R.lift-square Δ Δ′ map square a (N.Type.code D))
    (subst (λ V → Sub.TypedRen (N.native-extension D) (Native.extend Γ′ V) (Pure.lift map))
      (sym (read-type D)) (subst (Sub.TypedRen (N.native-extension D) (Native.extend Γ′ (Raw.rename map (N.read-type D))))
        (sym lift-map) (Sub.typed-ren-lift {Γ = Γ} {Δ = Γ′} typed (N.read-type D))))
    where
    lift-map : Pure.lift map ≡ Raw.liftRenaming map
    lift-map = funExt (λ i → St.fin-cases (λ j → Pure.lift map j ≡ Raw.liftRenaming map j) i refl (λ _ → refl))

weakening : {Γ : Native.Context n} {Δ : C.Context n} (D : N.Type Γ Δ a)
  → Renaming Γ Δ (N.native-extension D) (N.code-extension D)
weakening D = context-map fsuc (λ _ → refl) Sub.typed-ren-shift

weaken-family : {Γ : Native.Context n} {Δ : C.Context n} (D : N.Type Γ Δ r) (A : N.Type Γ Δ a)
  → N.Type (N.native-extension A) (N.code-extension A) r
  → N.Type (N.native-extension (Along.type (weakening D) A)) (N.code-extension (Along.type (weakening D) A)) r
weaken-family D A = Along.type (Along.lift (weakening D) A)

private
  lift-agrees : (ρ : Fin m → Fin n) → Pure.lift ρ ≡ Raw.liftRenaming ρ
  lift-agrees ρ = funExt (λ i → St.fin-cases (λ j → Pure.lift ρ j ≡ Raw.liftRenaming ρ j) i refl (λ _ → refl))

product-read : {Γ : Native.Context m} {Δ : C.Context m}
  {Γ′ : Native.Context n} {Δ′ : C.Context n} (ρ : Renaming Γ Δ Γ′ Δ′)
  (A : N.Type Γ Δ a) {b : Nat} (B : N.Type (N.native-extension A) (N.code-extension A) b)
  → N.read-type (Along.type ρ (N.product A B))
    ≡ N.read-type (N.product (Along.type ρ A) (Along.type (Along.lift ρ A) B))
product-read ρ A B = Along.read-type ρ (N.product A B)
  ∙ cong₂ Raw.pi (sym (Along.read-type ρ A))
    (sym (Along.read-type (Along.lift ρ A) B
      ∙ cong (λ τ → Raw.rename τ (N.read-type B)) (lift-agrees (Renaming.map ρ))))

import NativeInversion as Inversion
import NativeConfluence as Confluence
import DependentCombinatoryReadback as Readback

module OpenFunction {n a b : Nat} {Γ : Native.Context n} {Δ : C.Context n}
  (wf : Native.WellFormed Γ) (A : N.Type Γ Δ a)
  (B : N.Type (N.native-extension A) (N.code-extension A) b) (f : N.Term (N.product A B)) where
  private
    ρ = weakening A
    D = Along.type ρ A
    E = Along.type (Along.lift ρ A) B
    wf′ = N.extension-wellformed wf A
    f′ = N.convert (N.product D E) (Inversion.beta-path
      (N.weaken-type-read A (N.product A B) ∙ sym (Along.read-type ρ (N.product A B)) ∙ product-read ρ A B)) (N.weaken-term A f)
    x = N.convert D (Inversion.beta-path (N.weaken-type-read A A ∙ sym (Along.read-type ρ A))) (N.newest A)
    output = N.application wf′ D E f′ x
    source-type : Raw.substitute (N.read-type E) (N.read-term x) ≡ N.read-type B
    source-type = cong (λ E → Raw.substitute E (Raw.var fzero))
      (Along.read-type (Along.lift ρ A) B
        ∙ cong (λ τ → Raw.rename τ (N.read-type B)) (lift-agrees fsuc))
      ∙ Readback.opening-identity (N.read-type B)
    result-type : Native.Beta (N.read-type (N.instantiate wf′ D E x)) (N.read-type B)
    result-type = Native.beta-trans (Native.beta-sym (Confluence.steps-beta (N.Instantiation.forwards wf′ D E x)))
      (Inversion.beta-path source-type)

  term : N.Term B
  term = N.convert B result-type output

  forwards : Raw.Steps (Raw.app (Raw.shift (N.read-term f)) (Raw.var fzero)) (N.read-term term)
  forwards = subst (λ t → Raw.Steps t (N.read-term term))
    (cong (λ f → Raw.app f (Raw.var fzero)) (N.weaken-term-read A f))
    (N.Application.forwards wf′ D E f′ x)

read-path : {Γ : Native.Context m} {Δ : C.Context m}
  {Γ′ : Native.Context n} {Δ′ : C.Context n} (ρ : Renaming Γ Δ Γ′ Δ′)
  {r s : Nat} (D : N.Type Γ Δ r) (E : N.Type Γ Δ s)
  → N.read-type D ≡ N.read-type E → N.read-type (Along.type ρ D) ≡ N.read-type (Along.type ρ E)
read-path ρ D E eq = Along.read-type ρ D ∙ cong (Raw.rename (Renaming.map ρ)) eq ∙ sym (Along.read-type ρ E)
