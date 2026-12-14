{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedEquality where

-- Relevant data determines a checked record. Its irrelevant evidence is
-- transported only to inhabit the intermediate records along the path.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (_∧_)
open import CombinatoryCheckedNormal
open import CombinatoryCheckedSubstitutions using (Sub; environment; proper)
import CombinatoryCheckedSubstitutions as S
import CombinatoryChecked as Checked
import CombinatoryNormalContexts as Context
import CombinatoryNormalCertificates as Cert
import CombinatoryNormalAlgebra as N
import CombinatoryMetadataTyping as Meta
import CombinatoryCanonicalMetadata as Canon
import CombinatoryCanonicalInputs as Inputs
import DependentStrongImages as Strong
import CombinatoryMetadataUniqueness as Unique
import CombinatoryMetadataEnvironments as Env
import NativeConfluence as Confluence
import NativeTyping as Native
private variable m n r : Nat

context-path : {Γ Δ : Con n} → Con.telescope Γ ≡ Con.telescope Δ → Γ ≡ Δ
context-path {Γ = context Γ p} {context Δ q} e i = context (e i)
  (subst (λ t → Checked.Succeeds (Context.check t)) (λ j → e (i ∧ j)) p)

type-path : {Γ : Con n} {A B : Ty Γ r} → Ty.code A ≡ Ty.code B → A ≡ B
type-path {Γ = Γ} {type A p} {type B q} e i = type (e i)
  (subst (λ t → Checked.Succeeds (Cert.check-type (native Γ) (scope Γ) _ t)) (λ j → e (i ∧ j)) p)

term-path : {Γ : Con n} {A : Ty Γ r} {t u : Tm A} → Tm.code t ≡ Tm.code u → t ≡ u
term-path {A = A} {term t p} {term u q} e i = term (e i)
  (subst (λ t → Checked.Succeeds (Cert.check-term (backend-type A) t)) (λ j → e (i ∧ j)) p)

sub-path : {Γ : Con n} {Δ : Con m} {σ τ : Sub Γ Δ} → S.Sub.images σ ≡ S.Sub.images τ → σ ≡ τ
sub-path {Γ = Γ} {Δ} {S.substitution σ p} {S.substitution τ q} e i = S.substitution (e i)
  (subst (λ t → Checked.Succeeds (S.check Γ Δ t)) (λ j → e (i ∧ j)) p)

sub-beta : {Γ : Con n} {Δ : Con m} {σ τ : Sub Γ Δ}
  → (∀ i → Native.Beta (Env.values (environment σ) i) (Env.values (environment τ) i)) → σ ≡ τ
sub-beta {σ = σ} {τ} e = sub-path (funExt λ i → Unique.unique refl
  (environment σ i) (environment τ i) (proper σ i) (proper τ i)
  (Confluence.normal-beta-unique
    (Strong.readback-normal (Inputs.strong (Canon.normal (environment σ i))))
    (Strong.readback-normal (Inputs.strong (Canon.normal (environment τ i)))) (e i)))

type-beta : {Γ : Con n} {A B : Ty Γ r}
  → Native.Beta (N.read-type (backend-type A)) (N.read-type (backend-type B)) → A ≡ B
type-beta {A = A} {B} e = type-path (Unique.unique refl
  (N.TypeEvidence.canonical (type-evidence A)) (N.TypeEvidence.canonical (type-evidence B))
  (N.TypeEvidence.proper (type-evidence A)) (N.TypeEvidence.proper (type-evidence B))
  (Confluence.normal-beta-unique
    (Strong.readback-normal (Inputs.strong (Canon.normal (N.TypeEvidence.canonical (type-evidence A)))))
    (Strong.readback-normal (Inputs.strong (Canon.normal (N.TypeEvidence.canonical (type-evidence B))))) e))

term-code-beta : {s : Nat} {Γ : Con n} {A : Ty Γ r} {B : Ty Γ s} (t : Tm A) (u : Tm B)
  → Native.Beta (N.read-term (backend-term t)) (N.read-term (backend-term u)) → Tm.code t ≡ Tm.code u
term-code-beta t u e = Unique.unique refl
  (N.TermEvidence.canonical (term-evidence t)) (N.TermEvidence.canonical (term-evidence u))
  (N.TermEvidence.proper (term-evidence t)) (N.TermEvidence.proper (term-evidence u))
  (Confluence.normal-beta-unique
    (Strong.readback-normal (Inputs.strong (Canon.normal (N.TermEvidence.canonical (term-evidence t)))))
    (Strong.readback-normal (Inputs.strong (Canon.normal (N.TermEvidence.canonical (term-evidence u))))) e)

term-path-over : {Γ : Con n} {A B : Ty Γ r} {t : Tm A} {u : Tm B}
  → (p : A ≡ B) → Tm.code t ≡ Tm.code u → PathP (λ i → Tm (p i)) t u
term-path-over {t = term t ht} {u = term u hu} p e i = term (e i)
  (transport (λ j → Checked.Succeeds (Cert.check-term (backend-type (p (i ∧ j))) (e (i ∧ j)))) ht)
