{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRealizationSubstitution where

-- The actual four-child code substitution preserves source realization.
-- This is the dependent family substitution needed by quotation and by
-- the executable hereditary evaluator; its action has no native premise.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryAnnotatedOpening as Opening
import CombinatoryFamilyNaturality as Family
import CombinatoryLogical as L
open import CombinatoryApplication using (q-pair)
open import SCoherence using (wk-pair)
private module S = A.CatalogueSource

private
  carry : ∀ {n} (Ω : S.Context n) (t : S.Code n) (f g : C.Tm (S.world Ω))
    → f ≡ g → S.Realizes Ω t f → S.Realizes Ω t g
  carry Ω t f g p = subst (S.Realizes Ω t) p

replace-realizes : ∀ {n m} (Ω : S.Context n) (Ψ : S.Context m)
  (ρ : Fin n → S.Code m) (σ : C.Sub (S.world Ψ) (S.world Ω))
  → ((i : Fin n) → S.Realizes Ψ (ρ i) (C.subTm (S.environment Ω i) σ))
  → {t : S.Code n} {v : C.Tm (S.world Ω)} → S.Realizes Ω t v
  → S.Realizes Ψ (Opening.replace ρ t) (C.subTm v σ)
replace-realizes Ω Ψ ρ σ variables (S.universe-code i) = carry Ψ (S.universe i)
  (C.univ i) (C.subTm (C.univ i) σ) (sym (C.univ-sub i σ)) (S.universe-code i)
replace-realizes Ω Ψ ρ σ variables (S.atom-code h) = carry Ψ (S.atom h)
  (C.subTm (A.catalogue-closed h) (C.eps {Γ = S.world Ψ}))
  (C.subTm (C.subTm (A.catalogue-closed h) (C.eps {Γ = S.world Ω})) σ)
  (sym (C.tm-comp (A.catalogue-closed h) (C.eps {Γ = S.world Ω}) σ
    ∙ cong (C.subTm (A.catalogue-closed h)) (C.eta-empty (C.comp (C.eps {Γ = S.world Ω}) σ)))) (S.atom-code h)
replace-realizes Ω Ψ ρ σ variables (S.variable-code i) = variables i
replace-realizes Ω Ψ ρ σ variables
  (S.application-code a b {A = D} {B = E} {f = f} {x = x}
    {A′ = D′} {B′ = E′} {f′ = f′} {x′ = x′} rd re rf rx pD pE pf px) =
  carry Ψ (S.application a b (Opening.replace ρ D) (Opening.replace ρ E)
    (Opening.replace ρ f) (Opening.replace ρ x))
    (C.runAp M.d) (C.subTm (C.runAp M.old) σ) (sym M.natural) mapped
  where
  module M = Family.Application {Γ = S.world Ω} {Δ = S.world Ψ} a b D′ E′ f′ x′ pD pE pf px σ
  mapped : S.Realizes Ψ (S.application a b (Opening.replace ρ D) (Opening.replace ρ E)
    (Opening.replace ρ f) (Opening.replace ρ x)) (C.runAp M.d)
  mapped = S.application-code a b
    (replace-realizes Ω Ψ ρ σ variables rd) (replace-realizes Ω Ψ ρ σ variables re)
    (replace-realizes Ω Ψ ρ σ variables rf) (replace-realizes Ω Ψ ρ σ variables rx)
    M.pD′ M.M.pE M.pf′ M.px′

module Single {n : Nat} (Ω : S.Context n) (a : Nat) (D : S.Code n)
  (D′ : C.Tm (S.world Ω)) (rd : S.Realizes Ω D D′)
  (pd : C.tyOf D′ ≡ (zero , C.U a))
  (x : S.Code n) (x′ : C.Tm (S.world Ω)) (rx : S.Realizes Ω x x′)
  (px : C.tyOf x′ ≡ (a , C.El a D′ pd)) where
  private
    Γ = S.world Ω
    domain = C.El a D′ pd
    Ψ = S.extend Ω a D D′ rd pd
    guard = L.argument-guard domain x′ px
  substitution : C.Sub (S.world Ω) (S.world Ψ)
  substitution = C.single domain x′ guard
  private
    here : S.Realizes Ω x (C.subTm (C.q domain) substitution)
    here = carry Ω x x′ (C.subTm (C.q domain) substitution)
      (sym (q-pair C.id x′ guard)) rx
    there : (i : Fin n) → S.Realizes Ω (S.var i)
      (C.subTm (C.subTm (S.environment Ω i) (C.wk domain)) substitution)
    there i = carry Ω (S.var i) (S.environment Ω i)
      (C.subTm (C.subTm (S.environment Ω i) (C.wk domain)) substitution)
      (sym (C.tm-comp (S.environment Ω i) (C.wk domain) substitution
        ∙ cong (C.subTm (S.environment Ω i)) (wk-pair C.id x′ guard)
        ∙ C.tm-id (S.environment Ω i))) (S.variable-code i)
    variables : (i : Fin (suc n)) → S.Realizes Ω (Opening.single x i)
      (C.subTm (S.environment Ψ i) substitution)
    variables i = St.fin-cases (λ i → S.Realizes Ω (Opening.single x i)
      (C.subTm (S.environment Ψ i) substitution)) i here there

  realizes : {t : S.Code (suc n)} {v : C.Tm (S.world Ψ)}
    → S.Realizes Ψ t v → S.Realizes Ω (Opening.replace (Opening.single x) t) (C.subTm v substitution)
  realizes = replace-realizes Ψ Ω (Opening.single x) substitution variables
