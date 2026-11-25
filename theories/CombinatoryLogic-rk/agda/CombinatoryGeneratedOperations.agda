{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryGeneratedOperations where

-- Substitution closure of the independent generated presentation. The
-- checked algebra is used to construct irrelevant source certificates via
-- proved completeness; relevant outputs remain the same direct algorithms.
open import PTSPrelude
open import CombinatoryGeneratedNormal
open import CombinatoryGeneratedSubstitutions using (Sub)
import CombinatoryGeneratedSubstitutions as S
import CombinatoryGeneratedEquivalence as E
import CombinatoryGeneratedSubstitutionEquivalence as SE
import CombinatoryCheckedReindexing as Action
import CombinatoryCheckedComprehension as C
import CombinatoryCheckedComposition as Composition
import CombinatoryCheckedSubstitutionSemantics as SubSem
import CombinatoryCheckedOperations as Op
private variable n m l a b r : Nat

reindex-type : {Γ : Con n} {Δ : Con m} → Sub Γ Δ → Ty Δ r → Ty Γ r
reindex-type σ A = E.from-type (Action.reindex-type (SE.substitution σ) (E.type A))
reindex-term : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) {A : Ty Δ r} → Tm A → Tm (reindex-type σ A)
reindex-term σ t = E.from-term (Action.reindex-term (SE.substitution σ) (E.term t))

type-data : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) (A : Ty Δ r)
  → Ty.code (reindex-type σ A) ≡ S.reindex (Con.telescope Γ) (Con.telescope Δ) (S.Sub.images σ) (Ty.code A)
type-data σ A = refl
term-data : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) {A : Ty Δ r} (t : Tm A)
  → Tm.code (reindex-term σ t) ≡ S.reindex (Con.telescope Γ) (Con.telescope Δ) (S.Sub.images σ) (Tm.code t)
term-data σ t = refl

identity : (Γ : Con n) → Sub Γ Γ
identity Γ = SE.from-substitution (C.identity (E.context Γ))
compose : {Γ : Con n} {Δ : Con m} {Θ : Con l} → Sub Δ Θ → Sub Γ Δ → Sub Γ Θ
compose σ τ = SE.from-substitution (Composition.compose (SE.substitution σ) (SE.substitution τ))
terminal : (Γ : Con n) → Sub Γ empty
terminal Γ = SE.from-substitution (C.empty (E.context Γ))
projection : (Γ : Con n) (A : Ty Γ r) → Sub (extension Γ A) Γ
projection Γ A = SE.from-substitution (C.projection (E.context Γ) (E.type A))
pair : {Γ : Con n} {Δ : Con m} (A : Ty Δ r) (σ : Sub Γ Δ) → Tm (reindex-type σ A) → Sub Γ (extension Δ A)
pair A σ x = SE.from-substitution (C.pair (E.type A) (SE.substitution σ) (E.term x))
first : {Γ : Con n} {Δ : Con m} (A : Ty Δ r) → Sub Γ (extension Δ A) → Sub Γ Δ
first A σ = SE.from-substitution (C.first (E.type A) (SE.substitution σ))
second : {Γ : Con n} {Δ : Con m} (A : Ty Δ r) (σ : Sub Γ (extension Δ A)) → Tm (reindex-type (first A σ) A)
second A σ = E.from-term (C.second (E.type A) (SE.substitution σ))

single : (Γ : Con n) (A : Ty Γ a) → Tm A → Sub Γ (extension Γ A)
single Γ A x = SE.from-substitution (SubSem.Singleton.output (E.context Γ) (E.type A) (E.term x))
lift : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) (A : Ty Δ a) → Sub (extension Γ (reindex-type σ A)) (extension Δ A)
lift σ A = SE.from-substitution (SubSem.Lift.output (SE.substitution σ) (E.type A))

-- All constructor preservation laws are judgmental on complete records.
universe-preserved : (Γ : Con n) (i : Nat) → E.type (universe Γ i) ≡ Op.universe (E.context Γ) i
universe-preserved Γ i = refl
product-preserved : (Γ : Con n) (A : Ty Γ a) (B : Ty (extension Γ A) b)
  → E.type (product Γ A B) ≡ Op.product (E.context Γ) (E.type A) (E.type B)
product-preserved Γ A B = refl
function-preserved : (Γ : Con n) (A : Ty Γ a) {B : Ty (extension Γ A) b} (t : Tm B)
  → E.term (function Γ A t) ≡ Op.function (E.context Γ) (E.type A) (E.term t)
function-preserved Γ A t = refl
application-preserved : (Γ : Con n) (A : Ty Γ a) (B : Ty (extension Γ A) b) (f : Tm (product Γ A B)) (x : Tm A)
  → E.term (application Γ A B f x) ≡ Op.application (E.context Γ) (E.type A) (E.type B) (E.term f) (E.term x)
application-preserved Γ A B f x = refl
