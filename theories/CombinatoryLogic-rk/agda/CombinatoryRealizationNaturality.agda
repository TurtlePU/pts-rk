{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRealizationNaturality where

-- Renaming an independently annotated source tree reindexes its actual
-- QIIRT interpretation. Application metadata is reconstructed with proved
-- productFamily naturality; no native interpretation or eta is involved.
open import PTSPrelude
open import FiniteSyntax using (Fin; fsuc)
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryFamilyNaturality as Family

module Natural (Atom : Set) (closed : Atom → C.Tm C.empty) where
  module S = A.Source Atom closed
  private module T = A.Syntax Atom

  private
    carry : ∀ {n} (Ω : S.Context n) (t : S.Code n) (f g : C.Tm (S.world Ω))
      → f ≡ g → S.Realizes Ω t f → S.Realizes Ω t g
    carry Ω t f g p = subst (S.Realizes Ω t) p
    reverse : (X : Set) {x y : X} → x ≡ y → y ≡ x
    reverse X p = sym p

  rename-realizes : ∀ {n m} (Ω : S.Context n) (Ψ : S.Context m)
    (ρ : Fin n → Fin m) (σ : C.Sub (S.world Ψ) (S.world Ω))
    → ((i : Fin n) → C.subTm (S.environment Ω i) σ ≡ S.environment Ψ (ρ i))
    → {t : S.Code n} {v : C.Tm (S.world Ω)} → S.Realizes Ω t v
    → S.Realizes Ψ (T.rename ρ t) (C.subTm v σ)
  rename-realizes Ω Ψ ρ σ variables (S.universe-code i) = carry Ψ (T.universe i)
    (C.univ i) (C.subTm (C.univ i) σ) (sym (C.univ-sub i σ)) (S.universe-code i)
  rename-realizes Ω Ψ ρ σ variables (S.atom-code h) = carry Ψ (T.atom h)
    (C.subTm (closed h) (C.eps {Γ = S.world Ψ}))
    (C.subTm (C.subTm (closed h) (C.eps {Γ = S.world Ω})) σ)
    (sym (C.tm-comp (closed h) (C.eps {Γ = S.world Ω}) σ
      ∙ cong (C.subTm (closed h)) (C.eta-empty (C.comp (C.eps {Γ = S.world Ω}) σ)))) (S.atom-code h)
  rename-realizes Ω Ψ ρ σ variables (S.variable-code i) = carry Ψ (T.var (ρ i))
    (S.environment Ψ (ρ i)) (C.subTm (S.environment Ω i) σ)
    (sym (variables i)) (S.variable-code (ρ i))
  rename-realizes Ω Ψ ρ σ variables
    (S.application-code a b {A = D} {B = E} {f = f} {x = x}
      {A′ = D′} {B′ = E′} {f′ = f′} {x′ = x′} rd re rf rx pD pE pf px) =
    carry Ψ (T.application a b (T.rename ρ D) (T.rename ρ E) (T.rename ρ f) (T.rename ρ x))
      (C.runAp M.d) (C.subTm (C.runAp M.old) σ)
      (reverse (C.Tm (S.world Ψ)) M.natural) mapped
    where
    module M = Family.Application {Γ = S.world Ω} {Δ = S.world Ψ} a b D′ E′ f′ x′ pD pE pf px σ
    mapped : S.Realizes Ψ (T.application a b (T.rename ρ D) (T.rename ρ E) (T.rename ρ f) (T.rename ρ x))
      (C.runAp M.d)
    mapped = S.application-code a b
      (rename-realizes Ω Ψ ρ σ variables rd) (rename-realizes Ω Ψ ρ σ variables re)
      (rename-realizes Ω Ψ ρ σ variables rf) (rename-realizes Ω Ψ ρ σ variables rx)
      M.pD′ M.M.pE M.pf′ M.px′

  weaken-realizes : ∀ {n} (Ω : S.Context n) (a : Nat) (D : S.Code n)
    (D′ : C.Tm (S.world Ω)) (rd : S.Realizes Ω D D′) (pd : C.tyOf D′ ≡ (zero , C.U a))
    → {t : S.Code n} {v : C.Tm (S.world Ω)} → S.Realizes Ω t v
    → S.Realizes (S.extend Ω a D D′ rd pd) (T.rename fsuc t) (C.subTm v (C.wk (C.El a D′ pd)))
  weaken-realizes Ω a D D′ rd pd = rename-realizes Ω (S.extend Ω a D D′ rd pd)
    fsuc (C.wk (C.El a D′ pd)) (λ i → refl)

  closed-realizes : ∀ {n} (Ω : S.Context n) {t : S.Code zero} {v : C.Tm C.empty}
    → S.Realizes S.empty t v → S.Realizes Ω (T.rename (λ ()) t) (C.subTm v C.eps)
  closed-realizes Ω = rename-realizes S.empty Ω (λ ()) C.eps (λ ())

module Catalogue = Natural A.CatalogueAtom A.catalogue-closed
