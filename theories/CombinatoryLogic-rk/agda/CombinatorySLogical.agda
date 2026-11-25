{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatorySLogical where

-- Dependent S has a canonical six-argument spine. Both its result guard
-- and the beta endpoint follow from the ordinary typed telescope alone.
open import PTSPrelude
open import StrongCombinatory
open import SCoherence using
  (sub-ext; fst-natural; snd-natural; q-sub; wk-pair)
open import CombinatoryApplication using (q-pair; mapAp; app-natural)
open import CombinatoryLogical using (instantiateAp; instantiate-type)
open import CombinatoryTransport
import SCanonical as SC
open import Cubical.Data.Sigma using (Σ≡Prop)

private
  variable
    Γ Δ Θ : Con
    a b : Nat

  wk-action : (A : Ty Δ a) (σ : Sub Γ (ext Δ A))
    → comp (wk A) σ ≡ fstS σ
  wk-action A σ = sym (fst-natural id σ) ∙ cong fstS (id-left σ)

  fst-lift : (σ : Sub Γ Δ) (A : Ty Δ a)
    (τ : Sub Θ (ext Γ (subTy A σ)))
    → fstS (comp (lift σ A) τ) ≡ comp σ (fstS τ)
  fst-lift σ A τ = fst-natural (lift σ A) τ
    ∙ cong (λ ν → comp ν τ) (beta-fst (comp σ (wk (subTy A σ)))
      (q (subTy A σ)) (liftType σ A))
    ∙ assoc σ (wk (subTy A σ)) τ ∙ cong (comp σ) (wk-action (subTy A σ) τ)

  q-lift : (σ : Sub Γ Δ) (A : Ty Δ a)
    (τ : Sub Θ (ext Γ (subTy A σ)))
    → subTm (q A) (comp (lift σ A) τ) ≡ subTm (q (subTy A σ)) τ
  q-lift σ A τ = sym (tm-comp (q A) (lift σ A) τ)
    ∙ cong (λ t → subTm t τ)
      (q-pair (comp σ (wk (subTy A σ))) (q (subTy A σ)) (liftType σ A))

  abstract
    projectionAp : ∀ {Γ Δ a b} {A : Ty Δ a} (σ : Sub Γ (ext Δ A))
      (B : Ty (ext Δ A) b) (f : Tm Γ)
      → tyOf f ≡ (max (suc a) b , subTy (Pi A B) (fstS σ))
      → Ap f (sndS σ)
    projectionAp {Γ = Γ} {Δ = Δ} {a = a} {b = b} {A = A} σ B f p =
      instantiateAp {Γ = Γ} {Δ = Δ} {a = a} {b = b}
        (fstS σ) A B f (sndS σ) p (sndType σ)

    projection-type : ∀ {Γ Δ a b} {A : Ty Δ a} (σ : Sub Γ (ext Δ A))
      (B : Ty (ext Δ A) b) (f : Tm Γ)
      (p : tyOf f ≡ (max (suc a) b , subTy (Pi A B) (fstS σ)))
      → apTy (projectionAp σ B f p) ≡ (b , subTy B σ)
    projection-type {Γ = Γ} {Δ = Δ} {a = a} {b = b} {A = A} σ B f p =
      instantiate-type {Γ = Γ} {Δ = Δ} {a = a} {b = b}
        (fstS σ) A B f (sndS σ) p (sndType σ)
      ∙ λ i → b , subTy B (eta-pair σ i)

module Generic (a b c : Nat)
  (pB : Template.BGuard a b c)
  (pC : Template.One.CGuard a b c pB)
  (pCx : Template.Two.CxGuard a b c pB pC)
  (pCw : Template.Three.CxWeakGuard a b c pB pC pCx)
  (pG : Template.Four.GGuard a b c pB pC pCx pCw)
  (pD : Template.Four.DiagCGuard a b c pB pC pCx pCw)
  (pDx : Template.Five.DiagCxGuard a b c pB pC pCx pCw pG pD) where
  open Template a b c
  open Six pB pC pCx pCw pG pD pDx

  Ω : Con
  Ω = ΓABCfgx

  private
    L₁ = lift (wk F) A₃
    L₂ = lift (wk G) A₆
    L₃ = lift (wk A₇) A₇
    ρ₀ = comp L₃ σx
    ρ₁ = comp L₂ ρ₀

  ρ : Sub Ω (ext ΓABC A₃)
  ρ = comp L₁ ρ₁

  ω : Sub Ω ΓABC
  ω = comp (wk F) (comp (wk G) (wk A₇))

  ρ-fst : fstS ρ ≡ ω
  ρ-fst = fst-lift (wk F) A₃ ρ₁
    ∙ cong (comp (wk F))
      (fst-lift (wk G) A₆ ρ₀ ∙ cong (comp (wk G))
        (fst-lift (wk A₇) A₇ σx
          ∙ cong (comp (wk A₇)) (beta-fst id (q A₇) (qGuard A₇))
          ∙ id-right (wk A₇)))

  ρ-q : subTm (q A₃) ρ ≡ q A₇
  ρ-q = q-lift (wk F) A₃ ρ₁ ∙ q-lift (wk G) A₆ ρ₀
    ∙ q-lift (wk A₇) A₇ σx ∙ q-pair id (q A₇) (qGuard A₇)

  B-at : subTy B₃ ρ ≡ BxDiag
  B-at = sym (ty-comp B₃ L₁ ρ₁)
    ∙ sym (ty-comp B₆ L₂ ρ₀) ∙ sym (ty-comp B₇ L₃ σx)

  C-at : subTm Cweak ρ ≡ cFun
  C-at = tm-comp Cvar (wk A₃) ρ
    ∙ cong (subTm Cvar) (wk-action A₃ ρ ∙ ρ-fst)
    ∙ sym (tm-comp Cvar (wk F) (comp (wk G) (wk A₇)))
    ∙ sym (tm-comp (subTm Cvar (wk F)) (wk G) (wk A₇))

  private
    dCx : Ap Cweak (q A₃)
    dCx = ap a (suc b) A₄ (Pi B₄ (U c)) pC (qGuard A₃)
    dcx : Ap cFun (q A₇)
    dcx = ap a (suc b) A₈ (Pi B₈ (U c)) pD (qGuard A₇)

    cx-result : subRanked (apTy dCx) ρ ≡ apTy dcx
    cx-result = cong (λ X → subRanked X ρ) pCx
      ∙ (λ i → suc b , (Pi-sub B₃ (U c) ρ
        ∙ cong (Pi (subTy B₃ ρ)) (U-sub c (lift ρ B₃))
        ∙ cong (λ X → Pi X (U c)) B-at) i)
      ∙ sym pDx

  Cx-at : subTm Cx ρ ≡ cx
  Cx-at = app-natural-result dCx ρ C-at ρ-q dcx cx-result

  private
    g : Tm Ω
    g = sndS (wk A₇)
    g-path : gFun ≡ g
    g-path = q-sub (wk A₇)
    pg : tyOf g ≡ (max (suc a) b , Pi A₈ B₈)
    pg = cong tyOf (sym g-path) ∙ pG

  dgx : Ap g (q A₇)
  dgx = ap a b A₈ B₈ pg (qGuard A₇)

  gx-path : runAp dgx ≡ gx
  gx-path = app-guarded-cong refl refl (sym g-path) refl
    pg pG (qGuard A₇) (qGuard A₇)

  gx-at : tyOf (runAp dgx) ≡ (b , subTy B₃ ρ)
  gx-at = λ i → b , sym B-at i

  ρxy : Sub Ω (ext (ext ΓABC A₃) B₃)
  ρxy = pair ρ (runAp dgx) gx-at

  private
    dCxy : Ap CxWeak (q B₃)
    dCxy = ap b zero B₅ (U c) pCw (qGuard B₃)
    dCxgx : Ap cx gx
    dCxgx = ap b zero BxDiag (U c) pDx gxGuard

  codomain-square : subTy (ElApp dCxy c
    (appUType B₅ c CxWeak (q B₃) pCw (qGuard B₃))) ρxy ≡ body
  codomain-square = ElApp-natural-along dCxy c
    (appUType B₅ c CxWeak (q B₃) pCw (qGuard B₃)) ρxy
    (tm-comp Cx (wk B₃) ρxy ∙ cong (subTm Cx) (wk-pair ρ (runAp dgx) gx-at)
      ∙ Cx-at)
    (q-pair ρ (runAp dgx) gx-at ∙ gx-path) dCxgx
    (appUType BxDiag c cx gx pDx gxGuard)

  private
    codomain = ElApp dCxy c (appUType B₅ c CxWeak (q B₃) pCw (qGuard B₃))
    f : Tm Ω
    f = sndS (fstS (wk A₇))
    fFun : Tm Ω
    fFun = subTm (subTm (q F) (wk G)) (wk A₇)
    f-path : fFun ≡ f
    f-path = tm-comp (q F) (wk G) (wk A₇)
      ∙ q-sub (comp (wk G) (wk A₇))
      ∙ cong sndS (wk-action G (wk A₇))
    pf : tyOf f ≡ (max (suc a) (max (suc b) c) , subTy F ω)
    pf = cong tyOf (sym f-path) ∙ (λ i → max (suc a) (max (suc b) c) ,
      (ty-comp (subTy F (wk F)) (wk G) (wk A₇)
        ∙ ty-comp F (wk F) (comp (wk G) (wk A₇))) i)
    A-at : A₈ ≡ subTy A₃ ω
    A-at = ty-comp (subTy A₃ (wk F)) (wk G) (wk A₇)
      ∙ ty-comp A₃ (wk F) (comp (wk G) (wk A₇))
    px : tyOf (q A₇) ≡ (a , subTy A₃ ω)
    px = λ i → a , A-at i
    ρ-pair : pair ω (q A₇) px ≡ ρ
    ρ-pair = sub-ext _ ρ
      (beta-fst ω (q A₇) px ∙ sym ρ-fst)
      (beta-snd-derived ω (q A₇) px ∙ sym ρ-q ∙ q-sub ρ)

  dfx : Ap f (q A₇)
  dfx = instantiateAp ω A₃ (Pi B₃ codomain) f (q A₇) pf px

  private
    fx-type : tyOf (runAp dfx) ≡ (max (suc b) c , subTy (Pi B₃ codomain) ρ)
    fx-type = instantiate-type ω A₃ (Pi B₃ codomain) f (q A₇) pf px
      ∙ λ i → max (suc b) c , subTy (Pi B₃ codomain) (ρ-pair i)

  dfxgx : Ap (runAp dfx) (runAp dgx)
  dfxgx = instantiateAp ρ B₃ codomain (runAp dfx) (runAp dgx) fx-type gx-at

  rhs-type : apTy dfxgx ≡ (c , body)
  rhs-type = instantiate-type ρ B₃ codomain (runAp dfx) (runAp dgx) fx-type gx-at
    ∙ λ i → c , codomain-square i

  rhs : TmAt Ω body
  rhs = runAp dfxgx , rhs-type

  module Instance {Γ : Con} (σ : Sub Γ Ω) where
    Result : Ty Γ c
    Result = subTy body σ

    private
      σ₅ : Sub Γ ΓABCfg
      σ₅ = fstS σ
      σ₄ : Sub Γ ΓABCf
      σ₄ = fstS σ₅
      σ₃ : Sub Γ ΓABC
      σ₃ = fstS σ₄
      σ₂ : Sub Γ ΓAB
      σ₂ = fstS σ₃
      σ₁ : Sub Γ ΓA
      σ₁ = fstS σ₂
      σ₀ : Sub Γ empty
      σ₀ = fstS σ₁
      t₅ : Ty ΓABCfg (max (suc a) c)
      t₅ = Pi A₇ body
      t₄ : Ty ΓABCf (max (suc (max (suc a) b)) (max (suc a) c))
      t₄ = Pi G t₅
      t₃ : Ty ΓABC (tailRank a b c)
      t₃ = Pi F t₄
      t₂ : Ty ΓAB (max (suc (max (suc a) (suc b))) (tailRank a b c))
      t₂ = Pi CCode t₃
      t₁ : Ty ΓA (max (suc (suc a)) (max (suc (max (suc a) (suc b))) (tailRank a b c)))
      t₁ = Pi BCode t₂
      h : Tm Γ
      h = subTm (S-guarded a b c (pB , pC , pCx , pCw , pG , pD , pDx)) eps
      h-type : tyOf h ≡ (sRank a b c , subTy theType σ₀)
      h-type = λ i → sRank a b c , subTy theType (sym (eta-empty σ₀) i)

    dA : Ap h (sndS σ₁)
    dA = projectionAp σ₁ t₁ h h-type
    private
      pA : apTy dA ≡ (_ , subTy t₁ σ₁)
      pA = projection-type σ₁ t₁ h h-type

    dB : Ap (runAp dA) (sndS σ₂)
    dB = projectionAp σ₂ t₂ (runAp dA) pA
    private
      pB′ : apTy dB ≡ (_ , subTy t₂ σ₂)
      pB′ = projection-type σ₂ t₂ (runAp dA) pA

    dC : Ap (runAp dB) (sndS σ₃)
    dC = projectionAp σ₃ t₃ (runAp dB) pB′
    private
      pC′ : apTy dC ≡ (_ , subTy t₃ σ₃)
      pC′ = projection-type σ₃ t₃ (runAp dB) pB′

    df : Ap (runAp dC) (sndS σ₄)
    df = projectionAp σ₄ t₄ (runAp dC) pC′
    private
      pf′ : apTy df ≡ (_ , subTy t₄ σ₄)
      pf′ = projection-type σ₄ t₄ (runAp dC) pC′

    dg : Ap (runAp df) (sndS σ₅)
    dg = projectionAp σ₅ t₅ (runAp df) pf′
    private
      pg′ : apTy dg ≡ (_ , subTy t₅ σ₅)
      pg′ = projection-type σ₅ t₅ (runAp df) pf′

    dx : Ap (runAp dg) (sndS σ)
    dx = projectionAp σ body (runAp dg) pg′

    lhs-type : apTy dx ≡ (c , Result)
    lhs-type = projection-type σ body (runAp dg) pg′

    type-spine : Spine h 3
    type-spine = step (step (step done (sndS σ₁) dA) (sndS σ₂) dB) (sndS σ₃) dC

    spine : Spine h 6
    spine = step (step (step type-spine (sndS σ₄) df) (sndS σ₅) dg) (sndS σ) dx

    private
      x-path : subTm (q A₇) σ ≡ sndS σ
      x-path = q-sub σ
      g-path′ : subTm g σ ≡ sndS σ₅
      g-path′ = sym (snd-natural (wk A₇) σ) ∙ cong sndS (wk-action A₇ σ)
      f-path′ : subTm f σ ≡ sndS σ₄
      f-path′ = sym (snd-natural (fstS (wk A₇)) σ)
        ∙ cong sndS (sym (fst-natural (wk A₇) σ) ∙ cong fstS (wk-action A₇ σ))

    fx : Ap (sndS σ₄) (sndS σ)
    fx = retargetAp (mapAp dfx σ) f-path′ x-path

    gx′ : Ap (sndS σ₅) (sndS σ)
    gx′ = retargetAp (mapAp dgx σ) g-path′ x-path

    private
      fx-natural : subTm (runAp dfx) σ ≡ runAp fx
      fx-natural = app-natural dfx σ
        ∙ runAp-cong (mapAp dfx σ) fx f-path′ x-path refl
      gx-natural : subTm (runAp dgx) σ ≡ runAp gx′
      gx-natural = app-natural dgx σ
        ∙ runAp-cong (mapAp dgx σ) gx′ g-path′ x-path refl

    fxgx : Ap (runAp fx) (runAp gx′)
    fxgx = retargetAp (mapAp dfxgx σ) fx-natural gx-natural

    private
      rhs-natural : subTm (runAp dfxgx) σ ≡ runAp fxgx
      rhs-natural = app-natural dfxgx σ
        ∙ runAp-cong (mapAp dfxgx σ) fxgx fx-natural gx-natural refl

    rhs-type′ : apTy fxgx ≡ (c , Result)
    rhs-type′ = sym (cong tyOf rhs-natural)
      ∙ cong (λ T → subRanked T σ) rhs-type

    lhs rhs′ : TmAt Γ Result
    lhs = run spine , lhs-type
    rhs′ = runAp fxgx , rhs-type′

    beta : run spine ≡ runAp fxgx
    beta = beta-S a b c (pB , pC , pCx , pCw , pG , pD , pDx)
      type-spine (sndS σ₄) (sndS σ₅) (sndS σ)
      df dg dx fx gx′ fxgx (lhs-type ∙ sym rhs-type′)

    typed-beta : lhs ≡ rhs′
    typed-beta = Σ≡Prop (λ t → rankedSet (tyOf t) (c , Result)) beta

module Universal (a b c : Nat) where
  private module C = SC.Canonical a b c
  open Generic a b c C.pB C.pC C.pCx C.pCw C.pG C.pD C.pDx public

-- An intrinsically typed A, B, C, f, g, x telescope, with no result premise.
Arguments : Nat → Nat → Nat → Con → Set
Arguments a b c Γ = Sub Γ (Universal.Ω a b c)

module Instance {Γ : Con} (a b c : Nat) (σ : Arguments a b c Γ) where
  open Universal.Instance a b c σ public

-- BEGINAPPLYS
applyS : {Γ : Con} (a b c : Nat) (σ : Arguments a b c Γ)
  → TmAt Γ (Instance.Result a b c σ)
applyS a b c σ = Instance.lhs a b c σ

distributeS : {Γ : Con} (a b c : Nat) (σ : Arguments a b c Γ)
  → TmAt Γ (Instance.Result a b c σ)
distributeS a b c σ = Instance.rhs′ a b c σ

applyS-beta : {Γ : Con} (a b c : Nat) (σ : Arguments a b c Γ)
  → applyS a b c σ ≡ distributeS a b c σ
applyS-beta a b c σ = Instance.typed-beta a b c σ
-- ENDAPPLYS
