{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryFamilyNaturality where

-- Reindex the actual productFamily through its defining fresh-variable
-- application. The uniform decoder is derived, not supplied as a premise.
open import PTSPrelude
open import StrongCombinatory
import CombinatoryLogical as L
import CombinatoryFamilyRepresentation as R
open import CombinatoryTransport using (ElApp-natural-along)
open import CombinatoryApplication using (q-pair)
open import SCoherence using (wk-pair)

module Family {Γ : Con} (a b : Nat) (D E : Tm Γ)
  (pD : tyOf D ≡ (zero , U a))
  (pE : tyOf E ≡ (suc a , Pi (El a D pD) (U b))) where
  domain = El a D pD
  family = L.productFamily a b (D , pD) (E , pE)
  private
    d : Ap (subTm E (wk domain)) (q domain)
    d = L.PInstance.dBx a b D E pD pE
    pd : apTy d ≡ (zero , U b)
    pd = L.PInstance.family-type a b D E pD pE

  decode-application : {Δ : Con} (σ : Sub Δ Γ) (x : Tm Δ)
    (px : tyOf x ≡ (a , subTy domain σ)) (f : Tm Δ)
    (pf : subTm E σ ≡ f) (e : Ap f x) (pe : apTy e ≡ (zero , U b))
    → ElApp e b pe ≡ subTy family (pair σ x px)
  decode-application σ x px f pf e pe = sym (ElApp-natural-along d b pd (pair σ x px)
    (tm-comp E (wk domain) (pair σ x px) ∙ cong (subTm E) (wk-pair σ x px) ∙ pf)
    (q-pair σ x px) e pe)

  module Reindexed {Δ : Con} (σ : Sub Δ Γ) where
    D′ : Tm Δ
    D′ = subTm D σ
    E′ : Tm Δ
    E′ = subTm E σ
    pD′ : tyOf D′ ≡ (zero , U a)
    pD′ = El-sub-guard a D pD σ
    domain-path : El a D′ pD′ ≡ subTy domain σ
    domain-path = sym (El-sub-derived a D pD σ)
    pE-base : tyOf E′ ≡ (suc a , Pi (subTy domain σ) (U b))
    pE-base = cong (λ T → subRanked T σ) pE
      ∙ (λ i → suc a , Pi-sub domain (U b) σ i)
      ∙ λ i → suc a , Pi (subTy domain σ) (U-sub b (lift σ domain) i)

    decoded : {Θ : Con} (τ : Sub Θ Δ) (x : Tm Θ)
      (px : tyOf x ≡ (a , subTy domain (comp σ τ)))
      (e : Ap (subTm E′ τ) x) (pe : apTy e ≡ (zero , U b))
      → ElApp e b pe ≡ subTy family (pair (comp σ τ) x px)
    decoded τ x px e pe = decode-application (comp σ τ) x px (subTm E′ τ)
      (sym (tm-comp E σ τ)) e pe

    module Represented = R.Represented domain family σ D′ E′ pD′ domain-path pE-base decoded
    open Represented public using (pE; family-path; classifier-path; pF; application-result)

open import CombinatoryPiAlong using (argument-along)
open import SCoherence using (pair-cong; pair-nat-guard)

-- The reindexed annotated application computes the reindexing of the old
-- one, including its dependent codomain and literal result guard.
module Application {Γ Δ : Con} (a b : Nat) (D E f x : Tm Γ)
  (pD : tyOf D ≡ (zero , U a))
  (pE : tyOf E ≡ (suc a , Pi (El a D pD) (U b)))
  (pf : tyOf f ≡ (max (suc a) b , Pi (El a D pD) (L.productFamily a b (D , pD) (E , pE))))
  (px : tyOf x ≡ (a , El a D pD)) (σ : Sub Δ Γ) where
  module F = Family a b D E pD pE
  module M = F.Reindexed σ
  open M public using (D′; E′; pD′; pE)
  f′ = subTm f σ
  x′ = subTm x σ
  pf₀ : tyOf f′ ≡ (max (suc a) b , subTy (Pi F.domain F.family) σ)
  pf₀ = cong (λ T → subRanked T σ) pf
  pf′ = M.pF f′ pf₀
  px′ : tyOf x′ ≡ (a , El a D′ pD′)
  px′ = cong (λ T → subRanked T σ) px ∙ λ i → a , sym M.domain-path i
  d : Ap f′ x′
  d = makeAp (El a D′ pD′) (L.productFamily a b (D′ , pD′) (E′ , M.pE)) pf′ px′
  old : Ap f x
  old = makeAp F.domain F.family pf px
  private
    guard = L.argument-guard F.domain x px
    back = argument-along F.domain σ (El a D′ pD′) (sym M.domain-path) x′ px′
    paired : comp (single F.domain x guard) σ ≡ pair σ x′ back
    paired = pair-comp-derived id x guard σ
      ∙ pair-cong (id-left σ) refl (pair-nat-guard id x guard σ) back
    old-result : subRanked (apTy old) σ ≡ (b , subTy F.family (pair σ x′ back))
    old-result = λ i → b , (ty-comp F.family (single F.domain x guard) σ
      ∙ cong (subTy F.family) paired) i
    new-result : apTy d ≡ (b , subTy F.family (pair σ x′ back))
    new-result = M.application-result f′ x′ pf₀ px′

  result-path : subRanked (apTy old) σ ≡ apTy d
  result-path = old-result ∙ sym new-result
  natural : subTm (runAp old) σ ≡ runAp d
  natural = app-sub old σ d result-path
