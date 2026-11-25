{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatorySInputFamilies where

-- Build the dependent S type-family inputs from the actual first bracket
-- induction hypothesis. The template family is compared by source beta,
-- including its retained annotations and fresh-variable applications.
open import PTSPrelude
open import StrongCombinatory
import CombinatoryLogical as L
import CombinatoryAbstraction as Bracket
import CombinatorySLogical as SLogical
import CombinatorySPackage as Packages
import CombinatoryTypedPackages as Package
open import CombinatoryPiAlong using (lift-along; lift-along-guard; lift-along-single; argument-along; Pi-along)
open import CombinatoryTransport using (ElApp-natural-along; app-natural-result)
open import CombinatoryApplication using (q-pair; lift-pair)
open import SCoherence using (wk-pair; pair-cong; pair-nat-guard; snd-natural; open-cancel)

-- Dropping a newly supplied parameter commutes with the domain-aligned
-- lift. This proof is generic in the telescope, so it does not unfold S.
drop-lift-along : {Γ Δ : Con} {a b : Nat} (A : Ty Δ a) (B : Ty Δ b)
  (σ : Sub Γ Δ) (t : Tm Γ) (pt : tyOf t ≡ (b , subTy B σ))
  (D : Ty Γ a) (p : subTy A σ ≡ D)
  (q : subTy (subTy A (wk B)) (pair σ t pt) ≡ D)
  → comp (lift (wk B) A) (lift-along (subTy A (wk B)) (pair σ t pt) D q)
    ≡ lift-along A σ D p
drop-lift-along A B σ t pt D p q =
  lift-pair A (wk B) (comp (pair σ t pt) (wk D)) (StrongCombinatory.q D)
    (lift-along-guard (subTy A (wk B)) (pair σ t pt) D q)
  ∙ pair-cong
      (sym (assoc (wk B) (pair σ t pt) (wk D)) ∙ cong (λ ν → comp ν (wk D)) (wk-pair σ t pt))
      refl _ (lift-along-guard A σ D p)

module First {Γ : Con} (a b c : Nat) (pB₀ : Template.BGuard a b c)
  (A : Tm Γ) (pA : tyOf A ≡ (zero , U a))
  (bodyB : Tm (ext Γ (El a A pA))) (pBodyB : tyOf bodyB ≡ (zero , U b))
  (B : Tm Γ) (pB : tyOf B ≡ (suc a , Pi (El a A pA) (U b)))
  (lawB : Bracket.Law (El a A pA) bodyB B) where
  module T = Template a b c
  module O = T.One pB₀
  domain = El a A pA
  bodyDomain = El b bodyB pBodyB
  private
    pA′ = L.universe-guard a (eps {Γ = Γ}) A pA
  σA : Sub Γ T.ΓA
  σA = pair eps A pA′

  BCode-at : subTy T.BCode σA ≡ Pi domain (U b)
  BCode-at = Pi-sub T.A₀ (U b) σA
    ∙ cong (Pi (subTy T.A₀ σA)) (U-sub b (lift σA T.A₀))
    ∙ cong (λ D → Pi D (U b)) (L.decode-variable a eps A pA′ pA)
  pB′ : tyOf B ≡ (suc a , subTy T.BCode σA)
  pB′ = pB ∙ λ i → suc a , sym BCode-at i
  σAB : Sub Γ T.ΓAB
  σAB = pair σA B pB′

  A-at : subTy T.A₁ σAB ≡ domain
  A-at = L.weaken-pair T.A₀ T.BCode σA B pB′ ∙ L.decode-variable a eps A pA′ pA
  ρ : Sub (ext Γ domain) (ext T.ΓAB T.A₁)
  ρ = lift-along T.A₁ σAB domain A-at

  private
    ρguard = lift-along-guard T.A₁ σAB domain A-at
    function-path : subTm T.Bweak ρ ≡ subTm B (wk domain)
    function-path = tm-comp T.Bvar (wk T.A₁) ρ
      ∙ cong (subTm T.Bvar) (wk-pair (comp σAB (wk domain)) (q domain) ρguard)
      ∙ sym (tm-comp T.Bvar σAB (wk domain))
      ∙ cong (λ t → subTm t (wk domain)) (q-pair σA B pB′)
    argument-path : subTm (q T.A₁) ρ ≡ q domain
    argument-path = q-pair (comp σAB (wk domain)) (q domain) ρguard
    dOld : Ap T.Bweak (q T.A₁)
    dOld = ap a zero T.A₂ (U b) pB₀ (qGuard T.A₁)
    pOld : apTy dOld ≡ (zero , U b)
    pOld = appUType T.A₂ b T.Bweak (q T.A₁) pB₀ (qGuard T.A₁)
    dNew : Ap (subTm B (wk domain)) (q domain)
    dNew = L.PInstance.dBx a b A B pA pB
    pNew : apTy dNew ≡ (zero , U b)
    pNew = L.PInstance.family-type a b A B pA pB
    represented : subTy O.BFamily ρ ≡ L.productFamily a b (A , pA) (B , pB)
    represented = ElApp-natural-along dOld b pOld ρ function-path argument-path dNew pNew

  family-at : subTy O.BFamily ρ ≡ bodyDomain
  family-at = represented ∙ Bracket.Family.decoded a b A pA bodyB pBodyB B pB lawB

  CCode-at : subTy O.CCode σAB ≡ Pi domain (Pi bodyDomain (U c))
  CCode-at = sym (Pi-along T.A₁ (Pi O.BFamily (U c)) σAB domain A-at)
    ∙ cong (Pi domain) (Pi-sub O.BFamily (U c) ρ)
    ∙ cong (λ X → Pi domain (Pi (subTy O.BFamily ρ) X)) (U-sub c (lift ρ O.BFamily))
    ∙ cong (λ D → Pi domain (Pi D (U c))) family-at

  module Next (C : Tm Γ)
    (pC : tyOf C ≡ (max (suc a) (suc b) , Pi domain (Pi bodyDomain (U c)))) where
    pC′ : tyOf C ≡ (max (suc a) (suc b) , subTy O.CCode σAB)
    pC′ = pC ∙ λ i → max (suc a) (suc b) , sym CCode-at i
    σABC : Sub Γ O.ΓABC
    σABC = pair σAB C pC′

    module Second (pC₀ : O.CGuard) (pCx₀ : T.Two.CxGuard pB₀ pC₀)
      (pCw₀ : T.Three.CxWeakGuard pB₀ pC₀ pCx₀)
      (bodyC : Tm (ext Γ domain))
      (pBodyC : tyOf bodyC ≡ (suc b , Pi bodyDomain (U c)))
      (lawC : Bracket.Law domain bodyC C) where
      module R = T.Four pB₀ pC₀ pCx₀ pCw₀
      resultFamily = L.productFamily b c (bodyB , pBodyB) (bodyC , pBodyC)
      A₃-at : subTy O.A₃ σABC ≡ domain
      A₃-at = L.weaken-pair T.A₁ O.CCode σAB C pC′ ∙ A-at
      ρC : Sub (ext Γ domain) (ext O.ΓABC O.A₃)
      ρC = lift-along O.A₃ σABC domain A₃-at
      dropC : comp (lift (wk O.CCode) T.A₁) ρC ≡ ρ
      dropC = drop-lift-along T.A₁ O.CCode σAB C pC′ domain A-at A₃-at
      B₃-at : subTy O.B₃ ρC ≡ bodyDomain
      B₃-at = ty-comp O.BFamily (lift (wk O.CCode) T.A₁) ρC
        ∙ cong (subTy O.BFamily) dropC ∙ family-at
      private
        ρCguard = lift-along-guard O.A₃ σABC domain A₃-at
        function-C : subTm O.Cweak ρC ≡ subTm C (wk domain)
        function-C = tm-comp O.Cvar (wk O.A₃) ρC
          ∙ cong (subTm O.Cvar) (wk-pair (comp σABC (wk domain)) (q domain) ρCguard)
          ∙ sym (tm-comp O.Cvar σABC (wk domain))
          ∙ cong (λ t → subTm t (wk domain)) (q-pair σAB C pC′)
        argument-C : subTm (q O.A₃) ρC ≡ q domain
        argument-C = q-pair (comp σABC (wk domain)) (q domain) ρCguard
        dCx : Ap O.Cweak (q O.A₃)
        dCx = ap a (suc b) O.A₄ (Pi O.B₄ (U c)) pC₀ (qGuard O.A₃)
        Cp = cong (λ X → subRanked X (wk domain)) pC
        dC : Ap (subTm C (wk domain)) (q domain)
        dC = L.instantiateAp (wk domain) domain (Pi bodyDomain (U c))
          (subTm C (wk domain)) (q domain) Cp refl
        dC-type : apTy dC ≡ (suc b , Pi bodyDomain (U c))
        dC-type = L.instantiate-type (wk domain) domain (Pi bodyDomain (U c))
          (subTm C (wk domain)) (q domain) Cp refl
          ∙ (λ i → suc b , subTy (Pi bodyDomain (U c)) (eta-pair id i))
          ∙ λ i → suc b , ty-id (Pi bodyDomain (U c)) i
        dCx-type : subRanked (apTy dCx) ρC ≡ (suc b , Pi bodyDomain (U c))
        dCx-type = cong (λ X → subRanked X ρC) pCx₀
          ∙ (λ i → suc b , Pi-sub O.B₃ (U c) ρC i)
          ∙ (λ i → suc b , Pi (subTy O.B₃ ρC) (U-sub c (lift ρC O.B₃) i))
          ∙ λ i → suc b , Pi (B₃-at i) (U c)
        opened-body : subTm bodyC (pair (wk domain) (q domain) refl) ≡ bodyC
        opened-body = cong (subTm bodyC) (eta-pair id) ∙ tm-id bodyC
        dC-value : runAp dC ≡ bodyC
        dC-value = lawC (wk domain) (q domain) refl dC
          (dC-type ∙ sym (cong tyOf opened-body ∙ pBodyC)) ∙ opened-body

      Cx-at : subTm R.Cx ρC ≡ bodyC
      Cx-at = app-natural-result dCx ρC function-C argument-C dC (dCx-type ∙ sym dC-type) ∙ dC-value
      ρCy : Sub (ext (ext Γ domain) bodyDomain) (ext (ext O.ΓABC O.A₃) O.B₃)
      ρCy = lift-along O.B₃ ρC bodyDomain B₃-at
      private
        ρCyguard = lift-along-guard O.B₃ ρC bodyDomain B₃-at
        function-Cy : subTm R.CxWeak ρCy ≡ subTm bodyC (wk bodyDomain)
        function-Cy = tm-comp R.Cx (wk O.B₃) ρCy
          ∙ cong (subTm R.Cx) (wk-pair (comp ρC (wk bodyDomain)) (q bodyDomain) ρCyguard)
          ∙ sym (tm-comp R.Cx ρC (wk bodyDomain))
          ∙ cong (λ t → subTm t (wk bodyDomain)) Cx-at
        argument-Cy : subTm (q O.B₃) ρCy ≡ q bodyDomain
        argument-Cy = q-pair (comp ρC (wk bodyDomain)) (q bodyDomain) ρCyguard
        dOldCy : Ap R.CxWeak (q O.B₃)
        dOldCy = ap b zero R.B₅ (U c) pCw₀ (qGuard O.B₃)
        pOldCy = appUType R.B₅ c R.CxWeak (q O.B₃) pCw₀ (qGuard O.B₃)
        dNewCy : Ap (subTm bodyC (wk bodyDomain)) (q bodyDomain)
        dNewCy = L.PInstance.dBx b c bodyB bodyC pBodyB pBodyC
        pNewCy = L.PInstance.family-type b c bodyB bodyC pBodyB pBodyC
      fCodomain : Ty (ext (ext O.ΓABC O.A₃) O.B₃) c
      fCodomain = ElApp dOldCy c pOldCy
      fCodomain-at : subTy fCodomain ρCy ≡ resultFamily
      fCodomain-at = ElApp-natural-along dOldCy c pOldCy ρCy function-Cy argument-Cy dNewCy pNewCy

      F-at : subTy R.F σABC ≡ Pi domain (Pi bodyDomain resultFamily)
      F-at = sym (Pi-along O.A₃ (Pi O.B₃ fCodomain) σABC domain A₃-at)
        ∙ cong (Pi domain) (sym (Pi-along O.B₃ fCodomain ρC bodyDomain B₃-at))
        ∙ cong (λ X → Pi domain (Pi bodyDomain X)) fCodomain-at

      module Function (f : Tm Γ)
        (pf : tyOf f ≡ (max (suc a) (max (suc b) c) , Pi domain (Pi bodyDomain resultFamily))) where
        pf′ : tyOf f ≡ (max (suc a) (max (suc b) c) , subTy R.F σABC)
        pf′ = pf ∙ λ i → max (suc a) (max (suc b) c) , sym F-at i
        σABCf : Sub Γ R.ΓABCf
        σABCf = pair σABC f pf′
        A₆-at : subTy R.A₆ σABCf ≡ domain
        A₆-at = L.weaken-pair O.A₃ R.F σABC f pf′ ∙ A₃-at
        ρF : Sub (ext Γ domain) (ext R.ΓABCf R.A₆)
        ρF = lift-along R.A₆ σABCf domain A₆-at
        dropF : comp (lift (wk R.F) O.A₃) ρF ≡ ρC
        dropF = drop-lift-along O.A₃ R.F σABC f pf′ domain A₃-at A₆-at
        B₆-at : subTy R.B₆ ρF ≡ bodyDomain
        B₆-at = ty-comp O.B₃ (lift (wk R.F) O.A₃) ρF ∙ cong (subTy O.B₃) dropF ∙ B₃-at
        G-at : subTy R.G σABCf ≡ Pi domain bodyDomain
        G-at = sym (Pi-along R.A₆ R.B₆ σABCf domain A₆-at) ∙ cong (Pi domain) B₆-at

        module Argument (g : Tm Γ) (pg : tyOf g ≡ (max (suc a) b , Pi domain bodyDomain)) where
          pg′ : tyOf g ≡ (max (suc a) b , subTy R.G σABCf)
          pg′ = pg ∙ λ i → max (suc a) b , sym G-at i
          σABCfg : Sub Γ R.ΓABCfg
          σABCfg = pair σABCf g pg′
          A₇-at : subTy R.A₇ σABCfg ≡ domain
          A₇-at = L.weaken-pair R.A₆ R.G σABCf g pg′ ∙ A₆-at
          ρG : Sub (ext Γ domain) (ext R.ΓABCfg R.A₇)
          ρG = lift-along R.A₇ σABCfg domain A₇-at
          dropG : comp (lift (wk R.G) R.A₆) ρG ≡ ρF
          dropG = drop-lift-along R.A₆ R.G σABCf g pg′ domain A₆-at A₇-at

          module Result (pG₀ : R.GGuard) (pD₀ : R.DiagCGuard)
            (pDx₀ : T.Five.DiagCxGuard pB₀ pC₀ pCx₀ pCw₀ pG₀ pD₀)
            (bodyx : Tm (ext Γ domain)) (pBodyx : tyOf bodyx ≡ (b , bodyDomain))
            (lawG : Bracket.Law domain bodyx g) where
            module Six = T.Six pB₀ pC₀ pCx₀ pCw₀ pG₀ pD₀ pDx₀
            module Sem = SLogical.Generic a b c pB₀ pC₀ pCx₀ pCw₀ pG₀ pD₀ pDx₀
            private
              L₁ = lift (wk R.F) O.A₃
              L₂ = lift (wk R.G) R.A₆
              ρ-project : Sem.ρ ≡ comp L₁ L₂
              ρ-project = cong (comp L₁) (cong (comp L₂) (open-cancel R.A₇) ∙ id-right L₂)
            ρ-agrees : comp Sem.ρ ρG ≡ ρC
            ρ-agrees = cong (λ ν → comp ν ρG) ρ-project ∙ assoc L₁ L₂ ρG
              ∙ cong (comp L₁) dropG ∙ dropF
            private
              ρGguard = lift-along-guard R.A₇ σABCfg domain A₇-at
              function-g : subTm (sndS (wk R.A₇)) ρG ≡ subTm g (wk domain)
              function-g = sym (snd-natural (wk R.A₇) ρG)
                ∙ cong sndS (wk-pair (comp σABCfg (wk domain)) (q domain) ρGguard)
                ∙ snd-natural σABCfg (wk domain)
                ∙ cong (λ t → subTm t (wk domain)) (beta-snd-derived σABCf g pg′)
              argument-g : subTm (q R.A₇) ρG ≡ q domain
              argument-g = q-pair (comp σABCfg (wk domain)) (q domain) ρGguard
              gp = cong (λ X → subRanked X (wk domain)) pg
              dG : Ap (subTm g (wk domain)) (q domain)
              dG = L.instantiateAp (wk domain) domain bodyDomain (subTm g (wk domain)) (q domain) gp refl
              dG-type : apTy dG ≡ (b , bodyDomain)
              dG-type = L.instantiate-type (wk domain) domain bodyDomain (subTm g (wk domain)) (q domain) gp refl
                ∙ (λ i → b , subTy bodyDomain (eta-pair id i)) ∙ λ i → b , ty-id bodyDomain i
              oldG-type : subRanked (apTy Sem.dgx) ρG ≡ (b , bodyDomain)
              oldG-type = cong (λ X → subRanked X ρG) Sem.gx-at
                ∙ (λ i → b , ty-comp O.B₃ Sem.ρ ρG i)
                ∙ (λ i → b , subTy O.B₃ (ρ-agrees i)) ∙ λ i → b , B₃-at i
              opened-x : subTm bodyx (pair (wk domain) (q domain) refl) ≡ bodyx
              opened-x = cong (subTm bodyx) (eta-pair id) ∙ tm-id bodyx
              dG-value : runAp dG ≡ bodyx
              dG-value = lawG (wk domain) (q domain) refl dG
                (dG-type ∙ sym (cong tyOf opened-x ∙ pBodyx)) ∙ opened-x
            gx-at : subTm (runAp Sem.dgx) ρG ≡ bodyx
            gx-at = app-natural-result Sem.dgx ρG function-g argument-g dG (oldG-type ∙ sym dG-type) ∙ dG-value
            private
              body-guard = argument-along O.B₃ ρC bodyDomain B₃-at bodyx pBodyx
              tuple-path : comp Sem.ρxy ρG ≡ pair ρC bodyx body-guard
              tuple-path = pair-comp-derived Sem.ρ (runAp Sem.dgx) Sem.gx-at ρG
                ∙ pair-cong ρ-agrees gx-at (pair-nat-guard Sem.ρ (runAp Sem.dgx) Sem.gx-at ρG) body-guard
              body-single = single bodyDomain bodyx (L.argument-guard bodyDomain bodyx pBodyx)

            body-at : subTy Six.body ρG ≡ subTy resultFamily body-single
            body-at = sym (cong (λ X → subTy X ρG) Sem.codomain-square)
              ∙ ty-comp fCodomain Sem.ρxy ρG
              ∙ cong (subTy fCodomain) tuple-path
              ∙ sym (cong (subTy fCodomain) (lift-along-single O.B₃ ρC bodyDomain B₃-at bodyx pBodyx))
              ∙ sym (ty-comp fCodomain ρCy body-single)
              ∙ cong (λ X → subTy X body-single) fCodomain-at

            abstract
              output-type : subTy (Pi R.A₇ Six.body) σABCfg
                ≡ Pi domain (subTy resultFamily body-single)
              output-type = sym (Pi-along R.A₇ Six.body σABCfg domain A₇-at) ∙ cong (Pi domain) body-at

              packaged-output-ranked : PathP (λ _ → RankedTy Γ)
                (Package.rank (Packages.Generic.literal a b c
                  (pB₀ , pC₀ , pCx₀ , pCw₀ , pG₀ , pD₀ , pDx₀)) ,
                 subTy (Package.tail (Packages.Generic.literal a b c
                  (pB₀ , pC₀ , pCx₀ , pCw₀ , pG₀ , pD₀ , pDx₀))) σABCfg)
                (max (suc a) c , Pi domain (subTy resultFamily body-single))
              packaged-output-ranked = λ i → max (suc a) c , output-type i
