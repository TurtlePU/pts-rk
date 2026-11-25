{-# OPTIONS --cubical --safe --guardedness #-}
module NominalModelSClassifier where
open import PTSPrelude
open import NominalModel using (Model)
open import NominalStructure
open import NominalModelCodes using (CodeLaws; ranked-code-injective)
import NominalModelCodes as Codes
open import NominalModelApplication using (Application)
import NominalModelApplication as App
import NominalOperations as N
import NormalizedNaturalModel as Native
import NativeCombinators as Basis
import NormalizedModelAtoms as Atoms
import NormalizedFamilies as NF
import BoundedReduction as R
open import Cubical.Data.Unit using (tt)
open import FiniteSyntax using (Fin; fzero; fsuc)

private
  variable n : Nat
  v0 : R.Raw Nat (suc n)
  v0 = R.var fzero
  v1 : R.Raw Nat (suc (suc n))
  v1 = R.var (fsuc fzero)
  v2 : R.Raw Nat (suc (suc (suc n)))
  v2 = R.var (fsuc (fsuc fzero))
  v3 : R.Raw Nat (suc (suc (suc (suc n))))
  v3 = R.var (fsuc (fsuc (fsuc fzero)))
  v4 : R.Raw Nat (suc (suc (suc (suc (suc n)))))
  v4 = R.var (fsuc (fsuc (fsuc (fsuc fzero))))
  v5 : R.Raw Nat (suc (suc (suc (suc (suc (suc n))))))
  v5 = R.var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))

module Template (m : Model) (laws : CodeLaws m) (op : Application m)
  (Γ : N.Con) (a b c : Nat) where
  open Structure m
  open Codes.Laws m laws
  open App.Laws m op
  ΓA : Con
  ΓA = ext Γ (universe a)
  A₀ : Ty ΓA a
  A₀ = varEl a
  BCode : Ty ΓA (suc a)
  BCode = Pi A₀ (universe b)
  ΓAB : Con
  ΓAB = ext ΓA BCode
  A₁ : Ty ΓAB a
  A₁ = subTy A₀ (wk BCode)
  A₂ : Ty (ext ΓAB A₁) a
  A₂ = subTy A₁ (wk A₁)
  Bvar : Tm ΓAB
  Bvar = q BCode
  Bweak : Tm (ext ΓAB A₁)
  Bweak = subTm Bvar (wk A₁)
  BGuard : Set
  BGuard = tyOf Bweak ≡ (suc a , Pi A₂ (universe b))

  abstract
    BCode-code : code BCode ≡ R.pi v0 (R.U b)
    BCode-code = Pi-code A₀ (universe b) ∙ cong₂ R.pi (varEl-code {Γ} a) (universe-code b)
    A₁-code : code A₁ ≡ v1
    A₁-code = weaken-code A₀ BCode ∙ cong R.shift (varEl-code {Γ} a)
    A₂-code : code A₂ ≡ v2
    A₂-code = weaken-code A₁ A₁ ∙ cong R.shift A₁-code
    Bweak-code : body Bweak ≡ v1
    Bweak-code = weaken-body A₁ Bvar ∙ cong R.shift (q-code BCode)
    first-guard : BGuard
    first-guard = ranked-code-injective (tyOf Bweak) (suc a , Pi A₂ (universe b))
      (weaken-type-code A₁ Bvar ∙ cong R.shift (q-type-code BCode)
        ∙ cong (λ T → R.shift (R.shift T)) BCode-code
        ∙ sym (Pi-code A₂ (universe b) ∙ cong₂ R.pi A₂-code (universe-code b)))

  -- The next telescope stage depends only on its already-constructed family
  -- and code equation; instantiate this interface below with the actual Bx.
  module AfterFirst (BFamily : Ty (ext ΓAB A₁) b)
    (BFamily-code : code BFamily ≡ R.app v1 v0) where
    CCode : Ty ΓAB (max (suc a) (suc b))
    CCode = Pi {ΓAB} {a} {suc b} A₁
      (Pi {ext ΓAB A₁} {b} {zero} BFamily (universe {ext (ext ΓAB A₁) BFamily} c))
    ΓABC : Con
    ΓABC = ext ΓAB CCode
    A₃ : Ty ΓABC a
    A₃ = subTy {ΓABC} {ΓAB} {a} A₁ (wk {ΓAB} {max (suc a) (suc b)} CCode)
    B₃ : Ty (ext ΓABC A₃) b
    B₃ = subTy {ext ΓABC A₃} {ext ΓAB A₁} {b} BFamily
      (lift {ΓABC} {ΓAB} {a} (wk {ΓAB} {max (suc a) (suc b)} CCode) A₁)
    Cvar : Tm ΓABC
    Cvar = q {ΓAB} {max (suc a) (suc b)} CCode
    A₄ : Ty (ext ΓABC A₃) a
    A₄ = subTy {ext ΓABC A₃} {ΓABC} {a} A₃ (wk {ΓABC} {a} A₃)
    B₄ : Ty (ext (ext ΓABC A₃) A₄) b
    B₄ = subTy {ext (ext ΓABC A₃) A₄} {ext ΓABC A₃} {b} B₃
      (lift {ext ΓABC A₃} {ΓABC} {a} (wk {ΓABC} {a} A₃) A₃)
    Cweak : Tm (ext ΓABC A₃)
    Cweak = subTm {ext ΓABC A₃} {ΓABC} Cvar (wk {ΓABC} {a} A₃)
    CGuard : Set
    CGuard = tyOf {ext ΓABC A₃} Cweak ≡ (max (suc a) (suc b) ,
      Pi {ext ΓABC A₃} {a} {suc b} A₄
        (Pi {ext (ext ΓABC A₃) A₄} {b} {zero} B₄
          (universe {ext (ext (ext ΓABC A₃) A₄) B₄} c)))

    abstract
      CCode-code : code CCode ≡ R.pi v1 (R.pi (R.app v1 v0) (R.U c))
      CCode-code = Pi-code A₁ (Pi BFamily (universe c))
        ∙ cong₂ R.pi A₁-code
          (Pi-code BFamily (universe c) ∙ cong₂ R.pi BFamily-code (universe-code c))
      A₃-code : code A₃ ≡ v2
      A₃-code = weaken-code {ΓAB} {a} {max (suc a) (suc b)} A₁ CCode ∙ cong R.shift A₁-code
      A₄-code : code A₄ ≡ v3
      A₄-code = weaken-code {ΓABC} {a} {a} A₃ A₃ ∙ cong R.shift A₃-code
      B₃-code : code B₃ ≡ R.app v2 v0
      B₃-code = lift-wk-code {ΓAB} {a} {b} {max (suc a) (suc b)} CCode A₁ BFamily
        ∙ cong {A = R.Raw Nat (Native.length (N.rawCon (ext ΓAB A₁)))}
          {B = λ _ → R.Raw Nat (Native.length (N.rawCon (ext ΓABC A₃)))}
          (R.rename (R.liftRenaming fsuc)) BFamily-code
      B₄-code : code B₄ ≡ R.app v3 v0
      B₄-code = lift-wk-code {ΓABC} {a} {b} {a} A₃ A₃ B₃
        ∙ cong (R.rename (R.liftRenaming fsuc)) B₃-code
      Cweak-code : body Cweak ≡ v1
      Cweak-code = weaken-body {ΓABC} {a} A₃ Cvar
        ∙ cong R.shift (q-code {ΓAB} {max (suc a) (suc b)} CCode)
      second-guard : CGuard
      second-guard = ranked-code-injective {ext ΓABC A₃} (tyOf {ext ΓABC A₃} Cweak)
        (max (suc a) (suc b) , Pi A₄ (Pi B₄ (universe c)))
        (weaken-type-code {ΓABC} {a} A₃ Cvar
          ∙ cong R.shift (q-type-code {ΓAB} {max (suc a) (suc b)} CCode)
          ∙ cong (λ T → R.shift (R.shift T)) CCode-code
          ∙ sym (Pi-code A₄ (Pi B₄ (universe c)) ∙ cong₂ R.pi A₄-code
              (Pi-code B₄ (universe c) ∙ cong₂ R.pi B₄-code (universe-code c))))

  module One (pB : BGuard) where
    Bx : Tm (ext ΓAB A₁)
    Bx = apply A₂ (universe b) Bweak (q A₁) pB (qGuard A₁)
    BFamily : Ty (ext ΓAB A₁) b
    BFamily = El b Bx (universe-type A₂ b Bweak (q A₁) pB (qGuard A₁))

    abstract
      BFamily-code : code BFamily ≡ R.app v1 v0
      BFamily-code = El-code b Bx (universe-type A₂ b Bweak (q A₁) pB (qGuard A₁))
        ∙ app-code A₂ (universe b) Bweak (q A₁) pB (qGuard A₁)
        v1 v0 Bweak-code (q-code A₁) (tt , tt , tt)


    open AfterFirst BFamily BFamily-code public

  module Two (pB : BGuard) (pC : One.CGuard pB) where
    open One pB public
    Cx : Tm (ext ΓABC A₃)
    Cx = apply A₄ (Pi B₄ (universe c)) Cweak (q A₃) pC (qGuard A₃)
    CxGuard : Set
    CxGuard = tyOf Cx ≡ (suc b , Pi B₃ (universe c))
    Cx-code : body Cx ≡ R.app v1 v0
    Cx-code = app-code A₄ (Pi B₄ (universe c)) Cweak (q A₃) pC (qGuard A₃)
      v1 v0 Cweak-code (q-code A₃) (tt , tt , tt)
    third-guard : CxGuard
    third-guard = ranked-code-injective (tyOf Cx) (suc b , Pi B₃ (universe c))
      (cong (λ X → code (snd X)) (apply-type A₄ (Pi B₄ (universe c)) Cweak (q A₃) pC (qGuard A₃))
        ∙ return-q-code A₃ (Pi B₄ (universe c))
        ∙ cong (R.rename Codes.collapse)
          (Pi-code B₄ (universe c) ∙ cong₂ R.pi B₄-code (universe-code c))
        ∙ sym (Pi-code B₃ (universe c) ∙ cong₂ R.pi B₃-code (universe-code c)))

  module Three (pB : BGuard) (pC : One.CGuard pB) (pCx : Two.CxGuard pB pC) where
    open Two pB pC public
    B₅ : Ty (ext (ext ΓABC A₃) B₃) b
    B₅ = subTy B₃ (wk B₃)
    CxWeak : Tm (ext (ext ΓABC A₃) B₃)
    CxWeak = subTm Cx (wk B₃)
    CxWeakGuard : Set
    CxWeakGuard = tyOf CxWeak ≡ (suc b , Pi B₅ (universe c))
    B₅-code : code B₅ ≡ R.app v3 v1
    B₅-code = weaken-code B₃ B₃ ∙ cong R.shift B₃-code
    CxWeak-code : body CxWeak ≡ R.app v2 v1
    CxWeak-code = weaken-body B₃ Cx ∙ cong R.shift Cx-code
    fourth-guard : CxWeakGuard
    fourth-guard = ranked-code-injective (tyOf CxWeak) (suc b , Pi B₅ (universe c))
      (weaken-type-code B₃ Cx ∙ cong (λ X → R.shift (code (snd X))) pCx
        ∙ cong R.shift (Pi-code B₃ (universe c) ∙ cong₂ R.pi B₃-code (universe-code c))
        ∙ sym (Pi-code B₅ (universe c) ∙ cong₂ R.pi B₅-code (universe-code c)))

  module Four (pB : BGuard) (pC : One.CGuard pB) (pCx : Two.CxGuard pB pC)
    (pCw : Three.CxWeakGuard pB pC pCx) where
    open Three pB pC pCx public
    Cxy : Tm (ext (ext ΓABC A₃) B₃)
    Cxy = apply B₅ (universe c) CxWeak (q B₃) pCw (qGuard B₃)
    F : Ty ΓABC (max (suc a) (max (suc b) c))
    F = Pi A₃ (Pi B₃ (El c Cxy (universe-type B₅ c CxWeak (q B₃) pCw (qGuard B₃))))
    Cxy-code : body Cxy ≡ R.app (R.app v2 v1) v0
    Cxy-code = app-code B₅ (universe c) CxWeak (q B₃) pCw (qGuard B₃)
      (R.app v2 v1) v0 CxWeak-code (q-code B₃) ((tt , tt , tt) , tt , tt)
    F-code : code F ≡ R.pi v2 (R.pi (R.app v2 v0) (R.app (R.app v2 v1) v0))
    F-code = Pi-code A₃ _ ∙ cong₂ R.pi A₃-code
      (Pi-code B₃ _ ∙ cong₂ R.pi B₃-code
        (El-code c Cxy (universe-type B₅ c CxWeak (q B₃) pCw (qGuard B₃)) ∙ Cxy-code))

    ΓABCf : Con
    ΓABCf = ext ΓABC F
    A₆ : Ty ΓABCf a
    A₆ = subTy A₃ (wk F)
    B₆ : Ty (ext ΓABCf A₆) b
    B₆ = subTy B₃ (lift (wk F) A₃)
    G : Ty ΓABCf (max (suc a) b)
    G = Pi A₆ B₆
    ΓABCfg : Con
    ΓABCfg = ext ΓABCf G
    A₇ : Ty ΓABCfg a
    A₇ = subTy A₆ (wk G)
    B₇ : Ty (ext ΓABCfg A₇) b
    B₇ = subTy B₆ (lift (wk G) A₆)
    ΓABCfgx : Con
    ΓABCfgx = ext ΓABCfg A₇
    A₈ : Ty ΓABCfgx a
    A₈ = subTy A₇ (wk A₇)
    B₈ : Ty (ext ΓABCfgx A₈) b
    B₈ = subTy B₇ (lift (wk A₇) A₇)
    gFun : Tm ΓABCfgx
    gFun = subTm (q G) (wk A₇)
    cFun : Tm ΓABCfgx
    cFun = subTm (subTm (subTm Cvar (wk F)) (wk G)) (wk A₇)
    GGuard : Set
    GGuard = tyOf gFun ≡ (max (suc a) b , Pi A₈ B₈)
    DiagCGuard : Set
    DiagCGuard = tyOf cFun ≡ (max (suc a) (suc b) , Pi A₈ (Pi B₈ (universe c)))

    A₆-code : code A₆ ≡ v3
    A₆-code = weaken-code A₃ F ∙ cong R.shift A₃-code
    A₇-code : code A₇ ≡ v4
    A₇-code = weaken-code A₆ G ∙ cong R.shift A₆-code
    A₈-code : code A₈ ≡ v5
    A₈-code = weaken-code A₇ A₇ ∙ cong R.shift A₇-code
    B₆-code : code B₆ ≡ R.app v3 v0
    B₆-code = lift-wk-code F A₃ B₃ ∙ cong (R.rename (R.liftRenaming fsuc)) B₃-code
    B₇-code : code B₇ ≡ R.app v4 v0
    B₇-code = lift-wk-code G A₆ B₆ ∙ cong (R.rename (R.liftRenaming fsuc)) B₆-code
    B₈-code : code B₈ ≡ R.app v5 v0
    B₈-code = lift-wk-code A₇ A₇ B₇ ∙ cong (R.rename (R.liftRenaming fsuc)) B₇-code
    G-code : code G ≡ R.pi v3 (R.app v3 v0)
    G-code = Pi-code A₆ B₆ ∙ cong₂ R.pi A₆-code B₆-code
    gFun-code : body gFun ≡ v1
    gFun-code = weaken-body A₇ (q G) ∙ cong R.shift (q-code G)
    cFun-code : body cFun ≡ v3
    cFun-code = weaken-body A₇ (subTm (subTm Cvar (wk F)) (wk G))
      ∙ cong R.shift (weaken-body G (subTm Cvar (wk F))
        ∙ cong R.shift (weaken-body F Cvar ∙ cong R.shift (q-code CCode)))
    fifth-guard : GGuard
    fifth-guard = ranked-code-injective (tyOf gFun) (max (suc a) b , Pi A₈ B₈)
      (weaken-type-code A₇ (q G) ∙ cong R.shift (q-type-code G)
        ∙ cong (λ T → R.shift (R.shift T)) G-code
        ∙ sym (Pi-code A₈ B₈ ∙ cong₂ R.pi A₈-code B₈-code))
    sixth-guard : DiagCGuard
    sixth-guard = ranked-code-injective (tyOf cFun)
      (max (suc a) (suc b) , Pi A₈ (Pi B₈ (universe c)))
      (weaken-type-code A₇ (subTm (subTm Cvar (wk F)) (wk G))
        ∙ cong R.shift (weaken-type-code G (subTm Cvar (wk F)))
        ∙ cong (λ T → R.shift (R.shift T)) (weaken-type-code F Cvar)
        ∙ cong (λ T → R.shift (R.shift (R.shift T))) (q-type-code CCode)
        ∙ cong (λ T → R.shift (R.shift (R.shift (R.shift T)))) CCode-code
        ∙ sym (Pi-code A₈ (Pi B₈ (universe c)) ∙ cong₂ R.pi A₈-code
          (Pi-code B₈ (universe c) ∙ cong₂ R.pi B₈-code (universe-code c))))

  module Five (pB : BGuard) (pC : One.CGuard pB) (pCx : Two.CxGuard pB pC)
    (pCw : Three.CxWeakGuard pB pC pCx) (pG : Four.GGuard pB pC pCx pCw)
    (pD : Four.DiagCGuard pB pC pCx pCw) where
    open Four pB pC pCx pCw public
    σx : Sub ΓABCfgx (ext ΓABCfgx A₈)
    σx = single A₈ (q A₇) (qGuard A₇)
    BxDiag : Ty ΓABCfgx b
    BxDiag = subTy B₈ σx
    gx : Tm ΓABCfgx
    gx = apply A₈ B₈ gFun (q A₇) pG (qGuard A₇)
    cx : Tm ΓABCfgx
    cx = apply A₈ (Pi B₈ (universe c)) cFun (q A₇) pD (qGuard A₇)
    DiagCxGuard : Set
    DiagCxGuard = tyOf cx ≡ (suc b , Pi BxDiag (universe c))
    gxGuard : tyOf gx ≡ (b , subTy BxDiag id)
    gxGuard = apply-type A₈ B₈ gFun (q A₇) pG (qGuard A₇)
      ∙ cong (λ T → b , T) (sym (ty-id BxDiag))
    BxDiag-code : code BxDiag ≡ R.app v4 v0
    BxDiag-code = return-q-code A₇ B₈ ∙ cong (R.rename Codes.collapse) B₈-code
    gx-code : body gx ≡ R.app v1 v0
    gx-code = app-code A₈ B₈ gFun (q A₇) pG (qGuard A₇)
      v1 v0 gFun-code (q-code A₇) (tt , tt , tt)
    cx-code : body cx ≡ R.app v3 v0
    cx-code = app-code A₈ (Pi B₈ (universe c)) cFun (q A₇) pD (qGuard A₇)
      v3 v0 cFun-code (q-code A₇) (tt , tt , tt)
    seventh-guard : DiagCxGuard
    seventh-guard = ranked-code-injective (tyOf cx) (suc b , Pi BxDiag (universe c))
      (cong (λ X → code (snd X)) (apply-type A₈ (Pi B₈ (universe c)) cFun (q A₇) pD (qGuard A₇))
        ∙ return-q-code A₇ (Pi B₈ (universe c))
        ∙ cong (R.rename Codes.collapse)
          (Pi-code B₈ (universe c) ∙ cong₂ R.pi B₈-code (universe-code c))
        ∙ sym (Pi-code BxDiag (universe c) ∙ cong₂ R.pi BxDiag-code (universe-code c)))

  module Six (pB : BGuard) (pC : One.CGuard pB) (pCx : Two.CxGuard pB pC)
    (pCw : Three.CxWeakGuard pB pC pCx) (pG : Four.GGuard pB pC pCx pCw)
    (pD : Four.DiagCGuard pB pC pCx pCw) (pDx : Five.DiagCxGuard pB pC pCx pCw pG pD) where
    open Five pB pC pCx pCw pG pD public
    cxgx : Tm ΓABCfgx
    cxgx = apply BxDiag (universe c) cx gx pDx gxGuard
    resultType : Ty ΓABCfgx c
    resultType = El c cxgx (universe-type BxDiag c cx gx pDx gxGuard)
    theType : Ty Γ (Basis.sRank a b c)
    theType = Pi (universe a) (Pi BCode (Pi CCode (Pi F (Pi G (Pi A₇ resultType)))))
    result-code : code resultType ≡ R.app (R.app v3 v0) (R.app v1 v0)
    result-code = El-code c cxgx (universe-type BxDiag c cx gx pDx gxGuard)
      ∙ app-code BxDiag (universe c) cx gx pDx gxGuard
        (R.app v3 v0) (R.app v1 v0) cx-code gx-code ((tt , tt , tt) , (tt , tt , tt) , tt)
    type-code : code theType ≡ Basis.SType a b c
    type-code = Pi-code (universe a) _ ∙ cong₂ R.pi (universe-code a)
      (Pi-code BCode _ ∙ cong₂ R.pi BCode-code
        (Pi-code CCode _ ∙ cong₂ R.pi CCode-code
          (Pi-code F _ ∙ cong₂ R.pi F-code
            (Pi-code G _ ∙ cong₂ R.pi G-code
              (Pi-code A₇ resultType ∙ cong₂ R.pi A₇-code result-code)))))
    agrees : theType ≡ N.ty (Atoms.SType (N.rawCon Γ) a b c)
    agrees = cong (N.ty {Γ} {Basis.sRank a b c})
      (NF.nf-path {Γ = Native.context (N.rawCon Γ)} {A = R.U (Basis.sRank a b c)}
        {t = N.rawTy theType} {u = Atoms.SType (N.rawCon Γ) a b c} type-code)

  Guards : Set
  Guards = Σ BGuard λ pB → Σ (One.CGuard pB) λ pC → Σ (Two.CxGuard pB pC) λ pCx →
    Σ (Three.CxWeakGuard pB pC pCx) λ pCw → Σ (Four.GGuard pB pC pCx pCw) λ pG →
    Σ (Four.DiagCGuard pB pC pCx pCw) λ pD → Five.DiagCxGuard pB pC pCx pCw pG pD
  typeOfS : Guards → Ty Γ (Basis.sRank a b c)
  typeOfS (pB , pC , pCx , pCw , pG , pD , pDx) = Six.theType pB pC pCx pCw pG pD pDx
  comparison : (g : Guards) → typeOfS g ≡ N.ty (Atoms.SType (N.rawCon Γ) a b c)
  comparison (pB , pC , pCx , pCw , pG , pD , pDx) = Six.agrees pB pC pCx pCw pG pD pDx
  guards : Guards
  guards = first-guard , pC , pCx , pCw , pG , pD , pDx
    where
    pC = One.second-guard first-guard
    pCx = Two.third-guard first-guard pC
    pCw = Three.fourth-guard first-guard pC pCx
    pG = Four.fifth-guard first-guard pC pCx pCw
    pD = Four.sixth-guard first-guard pC pCx pCw
    pDx = Five.seventh-guard first-guard pC pCx pCw pG pD
