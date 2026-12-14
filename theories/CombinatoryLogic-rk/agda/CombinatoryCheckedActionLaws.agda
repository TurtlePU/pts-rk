{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedActionLaws where

-- These are equality paths of the checked normal representatives, derived
-- from original beta and canonical uniqueness, not extra quotient rules.
open import PTSPrelude
open import CombinatoryCheckedNormal
open import CombinatoryCheckedSubstitutions using (Sub)
open import CombinatoryCheckedComprehension using (identity; valuation)
open import CombinatoryCheckedComposition using (compose)
open import CombinatoryCheckedCategory using (identity-agrees; compose-agrees)
open import CombinatoryCheckedEquality using (type-beta; term-code-beta; term-path-over)
open import CombinatoryCheckedReindexing using (reindex-type; reindex-term)
import CombinatoryCheckedReindexing as Action
import CombinatoryNormalAlgebra as N
import NativeTyping as Native
import NativeValuations as V
import NativeConfluence as Confluence
import NativeInversion as Inversion
private variable l m n r : Nat

private
  type-agrees : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) (A : Ty Δ r)
    → Native.Beta (N.read-type (backend-type (reindex-type σ A)))
        (V.act (valuation σ) (N.read-type (backend-type A)))
  type-agrees σ A = Native.beta-sym (Confluence.steps-beta (Action.TypeAction.forwards σ A))

  term-agrees : {Γ : Con n} {Δ : Con m} (σ : Sub Γ Δ) {A : Ty Δ r} (t : Tm A)
    → Native.Beta (N.read-term (backend-term (reindex-term σ t)))
        (V.act (valuation σ) (N.read-term (backend-term t)))
  term-agrees σ t = Native.beta-sym (Confluence.steps-beta (Action.TermAction.forwards σ t))

  identity-action : (Γ : Con n) (t : Native.Term n) → Native.Beta (V.act (valuation (identity Γ)) t) t
  identity-action Γ t = Inversion.beta-path
    (V.same-action {σ = valuation (identity Γ)} {τ = V.identity (native Γ)} (identity-agrees Γ) t
      ∙ V.act-identity (native Γ) t)

  compose-action : {Γ : Con n} {Δ : Con m} {Θ : Con l}
    (σ : Sub Δ Θ) (τ : Sub Γ Δ) (t : Native.Term l)
    → Native.Beta (V.act (valuation τ) (V.act (valuation σ) t)) (V.act (valuation (compose σ τ)) t)
  compose-action σ τ t = Native.beta-trans (Inversion.beta-path (V.act-compose (valuation σ) (valuation τ) t))
    (V.equivalent-action {σ = V.compose (valuation σ) (valuation τ)} {τ = valuation (compose σ τ)}
      (λ i → Native.beta-sym (compose-agrees σ τ i)) t)

type-identity : (Γ : Con n) (A : Ty Γ r) → reindex-type (identity Γ) A ≡ A
type-identity Γ A = type-beta (Native.beta-trans (type-agrees (identity Γ) A)
  (identity-action Γ (N.read-type (backend-type A))))

term-identity : (Γ : Con n) {A : Ty Γ r} (t : Tm A)
  → PathP (λ i → Tm (type-identity Γ A i)) (reindex-term (identity Γ) t) t
term-identity Γ {A} t = term-path-over (type-identity Γ A)
  (term-code-beta (reindex-term (identity Γ) t) t
    (Native.beta-trans (term-agrees (identity Γ) t) (identity-action Γ (N.read-term (backend-term t)))))

type-compose : {Γ : Con n} {Δ : Con m} {Θ : Con l}
  (σ : Sub Δ Θ) (τ : Sub Γ Δ) (A : Ty Θ r)
  → reindex-type τ (reindex-type σ A) ≡ reindex-type (compose σ τ) A
type-compose σ τ A = type-beta (Native.beta-trans (type-agrees τ (reindex-type σ A))
  (Native.beta-trans (V.act-beta (valuation τ) (type-agrees σ A))
    (Native.beta-trans (compose-action σ τ (N.read-type (backend-type A)))
      (Native.beta-sym (type-agrees (compose σ τ) A)))))

term-compose : {Γ : Con n} {Δ : Con m} {Θ : Con l}
  (σ : Sub Δ Θ) (τ : Sub Γ Δ) {A : Ty Θ r} (t : Tm A)
  → PathP (λ i → Tm (type-compose σ τ A i))
      (reindex-term τ (reindex-term σ t)) (reindex-term (compose σ τ) t)
term-compose σ τ {A} t = term-path-over (type-compose σ τ A)
  (term-code-beta (reindex-term τ (reindex-term σ t)) (reindex-term (compose σ τ) t)
    (Native.beta-trans (term-agrees τ (reindex-term σ t))
      (Native.beta-trans (V.act-beta (valuation τ) (term-agrees σ t))
        (Native.beta-trans (compose-action σ τ (N.read-term (backend-term t)))
          (Native.beta-sym (term-agrees (compose σ τ) t))))))
