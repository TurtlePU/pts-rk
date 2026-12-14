{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatorySBracket where

-- The application branch of dependent bracket abstraction is a genuine
-- five-argument source S spine. No inhabitant of its final domain is needed.
open import PTSPrelude
open import StrongCombinatory
open import CombinatoryLogical using (instantiateAp; instantiate-type)
open import CombinatoryApplication using (mapAp; app-natural)
open import CombinatoryTransport using (mapSpine-along; retargetAp; runAp-cong)
import SCanonical as SC

private
  variable Γ Δ : Con

  abstract
    project : ∀ {Γ Δ a b} {A : Ty Δ a} (σ : Sub Γ (ext Δ A))
      (B : Ty (ext Δ A) b) (f : Tm Γ)
      → tyOf f ≡ (max (suc a) b , subTy (Pi A B) (fstS σ))
      → Ap f (sndS σ)
    project {Γ = Γ} {Δ = Δ} {a = a} {b = b} {A = A} σ B f p =
      instantiateAp {Γ = Γ} {Δ = Δ} {a = a} {b = b}
        (fstS σ) A B f (sndS σ) p (sndType σ)

    project-type : ∀ {Γ Δ a b} {A : Ty Δ a} (σ : Sub Γ (ext Δ A))
      (B : Ty (ext Δ A) b) (f : Tm Γ)
      (p : tyOf f ≡ (max (suc a) b , subTy (Pi A B) (fstS σ)))
      → apTy (project σ B f p) ≡ (b , subTy B σ)
    project-type {Γ = Γ} {Δ = Δ} {a = a} {b = b} {A = A} σ B f p =
      instantiate-type {Γ = Γ} {Δ = Δ} {a = a} {b = b}
        (fstS σ) A B f (sndS σ) p (sndType σ)
      ∙ λ i → b , subTy B (eta-pair σ i)

  abstract
    closed-action : {Γ Δ : Con} (h : Tm empty) (σ : Sub Δ Γ)
      → subTm (subTm h (eps {Γ = Γ})) σ ≡ subTm h (eps {Γ = Δ})
    closed-action h σ = tm-comp h eps σ ∙ cong (subTm h) (eta-empty (comp eps σ))

module Generic (a b c : Nat)
  (pB₀ : Template.BGuard a b c)
  (pC₀ : Template.One.CGuard a b c pB₀)
  (pCx : Template.Two.CxGuard a b c pB₀ pC₀)
  (pCw : Template.Three.CxWeakGuard a b c pB₀ pC₀ pCx)
  (pG : Template.Four.GGuard a b c pB₀ pC₀ pCx pCw)
  (pD : Template.Four.DiagCGuard a b c pB₀ pC₀ pCx pCw)
  (pDx : Template.Five.DiagCxGuard a b c pB₀ pC₀ pCx pCw pG pD) where
  private
    module T = Template.Six a b c pB₀ pC₀ pCx pCw pG pD pDx

  Inputs : Con
  Inputs = T.ΓABCfg

  module Prefix (σ₅ : Sub Γ Inputs) where
    private
      σ₄ : Sub Γ T.ΓABCf
      σ₄ = fstS σ₅
      σ₃ : Sub Γ T.ΓABC
      σ₃ = fstS σ₄
      σ₂ : Sub Γ (Template.ΓAB a b c)
      σ₂ = fstS σ₃
      σ₁ : Sub Γ (Template.ΓA a b c)
      σ₁ = fstS σ₂
      σ₀ : Sub Γ empty
      σ₀ = fstS σ₁
      t₅ : Ty Inputs (max (suc a) c)
      t₅ = Pi T.A₇ T.body
      t₄ : Ty T.ΓABCf (max (suc (max (suc a) b)) (max (suc a) c))
      t₄ = Pi T.G t₅
      t₃ : Ty T.ΓABC (tailRank a b c)
      t₃ = Pi T.F t₄
      t₂ : Ty (Template.ΓAB a b c)
        (max (suc (max (suc a) (suc b))) (tailRank a b c))
      t₂ = Pi T.CCode t₃
      t₁ : Ty (Template.ΓA a b c)
        (max (suc (suc a)) (max (suc (max (suc a) (suc b))) (tailRank a b c)))
      t₁ = Pi (Template.BCode a b c) t₂

    head : Tm Γ
    head = subTm (S-guarded a b c (pB₀ , pC₀ , pCx , pCw , pG , pD , pDx)) eps

    private
      head-type : tyOf head ≡ (sRank a b c , subTy T.theType σ₀)
      head-type = λ i → sRank a b c , subTy T.theType (sym (eta-empty σ₀) i)

    dA : Ap head (sndS σ₁)
    dA = project σ₁ t₁ head head-type
    private
      pA : apTy dA ≡ (_ , subTy t₁ σ₁)
      pA = project-type σ₁ t₁ head head-type

    dB : Ap (runAp dA) (sndS σ₂)
    dB = project σ₂ t₂ (runAp dA) pA
    private
      pB : apTy dB ≡ (_ , subTy t₂ σ₂)
      pB = project-type σ₂ t₂ (runAp dA) pA

    dC : Ap (runAp dB) (sndS σ₃)
    dC = project σ₃ t₃ (runAp dB) pB
    private
      pC : apTy dC ≡ (_ , subTy t₃ σ₃)
      pC = project-type σ₃ t₃ (runAp dB) pB

    df : Ap (runAp dC) (sndS σ₄)
    df = project σ₄ t₄ (runAp dC) pC
    private
      pf : apTy df ≡ (_ , subTy t₄ σ₄)
      pf = project-type σ₄ t₄ (runAp dC) pC

    dg : Ap (runAp df) (sndS σ₅)
    dg = project σ₅ t₅ (runAp df) pf

    Domain : Ty Γ a
    Domain = subTy T.A₇ σ₅
    Body : Ty (ext Γ Domain) c
    Body = subTy T.body (lift σ₅ T.A₇)

    result-type : apTy dg ≡ (max (suc a) c , Pi Domain Body)
    result-type = project-type σ₅ t₅ (runAp df) pf
      ∙ λ i → max (suc a) c , Pi-sub T.A₇ T.body σ₅ i

    result : TmAt Γ (Pi Domain Body)
    result = runAp dg , result-type

    type-spine : Spine head 3
    type-spine = step (step (step done (sndS σ₁) dA) (sndS σ₂) dB) (sndS σ₃) dC

    spine : Spine head 5
    spine = step (step type-spine (sndS σ₄) df) (sndS σ₅) dg

module Telescope (a b c : Nat) where
  private module C = SC.Canonical a b c
  open Generic a b c C.pB C.pC C.pCx C.pCw C.pG C.pD C.pDx public

-- Transport a distribution law while its closed head remains opaque.
private
  DistributionLaw : Tm empty → Set
  DistributionLaw h = ∀ {Γ} (sp : Spine (subTm h (eps {Γ = Γ})) 3)
    (f g x : Tm Γ) (df : Ap (run sp) f) (dg : Ap (runAp df) g)
    (dx : Ap (runAp dg) x) (fx : Ap f x) (gx : Ap g x)
    (fxgx : Ap (runAp fx) (runAp gx))
    → apTy dx ≡ apTy fxgx → runAp dx ≡ runAp fxgx

  abstract
    reindex-distribution : (h : Tm empty) → DistributionLaw h
      → (sp : Spine (subTm h (eps {Γ = Γ})) 3)
      → (f g : Tm Γ) (df : Ap (run sp) f) (dg : Ap (runAp df) g)
      → (σ : Sub Δ Γ) (x : Tm Δ) (dx : Ap (subTm (runAp dg) σ) x)
      → (fx : Ap (subTm f σ) x) (gx : Ap (subTm g σ) x)
      → (fxgx : Ap (runAp fx) (runAp gx))
      → apTy dx ≡ apTy fxgx → runAp dx ≡ runAp fxgx
    reindex-distribution h law sp f g df dg σ x dx fx gx fxgx ht
      with mapSpine-along sp σ (closed-action h σ)
    ... | sp′ , p = xp ∙ law sp′ (subTm f σ) (subTm g σ) x
        df′ dg′ dx′ fx gx fxgx (sym (cong tyOf xp) ∙ ht)
      where
      df′ : Ap (run sp′) (subTm f σ)
      df′ = retargetAp (mapAp df σ) p refl
      fp : subTm (runAp df) σ ≡ runAp df′
      fp = app-natural df σ ∙ runAp-cong (mapAp df σ) df′ p refl refl
      dg′ : Ap (runAp df′) (subTm g σ)
      dg′ = retargetAp (mapAp dg σ) fp refl
      gp : subTm (runAp dg) σ ≡ runAp dg′
      gp = app-natural dg σ ∙ runAp-cong (mapAp dg σ) dg′ fp refl refl
      dx′ : Ap (runAp dg′) x
      dx′ = retargetAp dx gp refl
      xp : runAp dx ≡ runAp dx′
      xp = runAp-cong dx dx′ gp refl refl

-- Reindexing a source abstraction spine preserves its distribution law.
abstract
  S-reindexed-beta : (a b c : Nat) (guards : Template.Guards a b c)
    (sp : Spine (subTm (S-guarded a b c guards) (eps {Γ = Γ})) 3)
    (f g : Tm Γ) (df : Ap (run sp) f) (dg : Ap (runAp df) g)
    (σ : Sub Δ Γ) (x : Tm Δ)
    (dx : Ap (subTm (runAp dg) σ) x)
    (fx : Ap (subTm f σ) x) (gx : Ap (subTm g σ) x)
    (fxgx : Ap (runAp fx) (runAp gx))
    → apTy dx ≡ apTy fxgx → runAp dx ≡ runAp fxgx
  S-reindexed-beta a b c guards = reindex-distribution
    (S-guarded a b c guards) (beta-S a b c guards)
