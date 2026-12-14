{-# OPTIONS --cubical --safe --guardedness #-}
module NominalContextSDirect where
open import PTSPrelude
import NominalModel as Interface
import NominalTotalDecoder as Decoder
import NominalTotalApplication as Application
import NominalReflexiveProjections as Projections
import NominalStructure as Structure
import NominalOperations as N
import NativeCombinators as Raw
import NominalModelCodes as Codes
import NominalAdaptedCodes as AdaptedCodes
import NormalizedModelAtoms as Atoms

import NominalModelApplication as Guarded
import NormalizedFamilies as NF
import NormalizedNaturalModel as Native
import BoundedReduction as R
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Unit using (tt)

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


-- The finite S classifier with proof-independent application/decoding data.
-- The only pairing guards are ordinary target comprehension laws.
module Recipes (model : Interface.Model) (decoder : Decoder.TotalDecoder model)
  (application : Application.TotalApplication model) where
  adapted : Interface.Model
  adapted = Projections.Adapt.toModel (Decoder.toModel model decoder)
  open Structure.Structure adapted
  module D = Decoder.TotalDecoder decoder
  module Ap = Application.TotalApplication application

  module Type (Γ : Con) (a b c : Nat) where
    ΓA = ext Γ (universe a)
    A₀ : Ty ΓA a
    A₀ = D.decode a (q (universe a))
    BCode : Ty ΓA (suc a)
    BCode = Pi A₀ (universe b)
    ΓAB = ext ΓA BCode
    A₁ : Ty ΓAB a
    A₁ = subTy A₀ (wk BCode)
    A₂ : Ty (ext ΓAB A₁) a
    A₂ = subTy A₁ (wk A₁)
    Bvar : Tm ΓAB
    Bvar = q BCode
    Bweak : Tm (ext ΓAB A₁)
    Bweak = subTm Bvar (wk A₁)
    Bx : Tm (ext ΓAB A₁)
    Bx = Ap.apply Bweak (q A₁)
    BFamily : Ty (ext ΓAB A₁) b
    BFamily = D.decode b Bx
    CCode : Ty ΓAB (max (suc a) (suc b))
    CCode = Pi A₁ (Pi BFamily (universe c))
    ΓABC = ext ΓAB CCode
    A₃ : Ty ΓABC a
    A₃ = subTy A₁ (wk CCode)
    B₃ : Ty (ext ΓABC A₃) b
    B₃ = subTy BFamily (lift (wk CCode) A₁)
    Cvar : Tm ΓABC
    Cvar = q CCode
    A₄ : Ty (ext ΓABC A₃) a
    A₄ = subTy A₃ (wk A₃)
    B₄ : Ty (ext (ext ΓABC A₃) A₄) b
    B₄ = subTy B₃ (lift (wk A₃) A₃)
    Cweak : Tm (ext ΓABC A₃)
    Cweak = subTm Cvar (wk A₃)
    Cx : Tm (ext ΓABC A₃)
    Cx = Ap.apply Cweak (q A₃)
    B₅ : Ty (ext (ext ΓABC A₃) B₃) b
    B₅ = subTy B₃ (wk B₃)
    CxWeak : Tm (ext (ext ΓABC A₃) B₃)
    CxWeak = subTm Cx (wk B₃)
    Cxy : Tm (ext (ext ΓABC A₃) B₃)
    Cxy = Ap.apply CxWeak (q B₃)
    F : Ty ΓABC (max (suc a) (max (suc b) c))
    F = Pi A₃ (Pi B₃ (D.decode c Cxy))
    ΓABCf = ext ΓABC F
    A₆ : Ty ΓABCf a
    A₆ = subTy A₃ (wk F)
    B₆ : Ty (ext ΓABCf A₆) b
    B₆ = subTy B₃ (lift (wk F) A₃)
    G : Ty ΓABCf (max (suc a) b)
    G = Pi A₆ B₆
    ΓABCfg = ext ΓABCf G
    A₇ : Ty ΓABCfg a
    A₇ = subTy A₆ (wk G)
    B₇ : Ty (ext ΓABCfg A₇) b
    B₇ = subTy B₆ (lift (wk G) A₆)
    ΓABCfgx = ext ΓABCfg A₇
    A₈ : Ty ΓABCfgx a
    A₈ = subTy A₇ (wk A₇)
    B₈ : Ty (ext ΓABCfgx A₈) b
    B₈ = subTy B₇ (lift (wk A₇) A₇)
    gFun : Tm ΓABCfgx
    gFun = subTm (q G) (wk A₇)
    cFun : Tm ΓABCfgx
    cFun = subTm (subTm (subTm Cvar (wk F)) (wk G)) (wk A₇)
    gx : Tm ΓABCfgx
    gx = Ap.apply gFun (q A₇)
    cx : Tm ΓABCfgx
    cx = Ap.apply cFun (q A₇)
    cxgx : Tm ΓABCfgx
    cxgx = Ap.apply cx gx
    body : Ty ΓABCfgx c
    body = D.decode c cxgx
    value : Ty Γ (Raw.sRank a b c)
    value = Pi (universe a) (Pi BCode (Pi CCode (Pi F (Pi G (Pi A₇ body)))))

  module Literal (laws : Codes.CodeLaws adapted) (Γ : N.Con) (a b c : Nat) where
    open Structure using (body; code)
    open Type Γ a b c renaming (body to resultType)
    open Codes using (ranked-code-injective)
    open Codes.Laws adapted laws
    private operation = Application.asApplication (AdaptedCodes.application model decoder application)
    open Guarded.Laws adapted operation

    BGuard : Set
    BGuard = tyOf Bweak ≡ (suc a , Pi A₂ (universe b))
    CGuard : Set
    CGuard = tyOf Cweak ≡ (max (suc a) (suc b) , Pi A₄ (Pi B₄ (universe c)))
    CxGuard : Set
    CxGuard = tyOf Cx ≡ (suc b , Pi B₃ (universe c))
    CxWeakGuard : Set
    CxWeakGuard = tyOf CxWeak ≡ (suc b , Pi B₅ (universe c))
    GGuard : Set
    GGuard = tyOf gFun ≡ (max (suc a) b , Pi A₈ B₈)
    DiagCGuard : Set
    DiagCGuard = tyOf cFun ≡ (max (suc a) (suc b) , Pi A₈ (Pi B₈ (universe c)))
    σx : Sub ΓABCfgx (ext ΓABCfgx A₈)
    σx = single A₈ (q A₇) (qGuard A₇)
    BxDiag : Ty ΓABCfgx b
    BxDiag = subTy B₈ σx
    DiagCxGuard : Set
    DiagCxGuard = tyOf cx ≡ (suc b , Pi BxDiag (universe c))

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

    BFamily-code : code BFamily ≡ R.app v1 v0
    BFamily-code = El-code b Bx (universe-type A₂ b Bweak (q A₁) first-guard (qGuard A₁))
      ∙ app-code A₂ (universe b) Bweak (q A₁) first-guard (qGuard A₁)
      v1 v0 Bweak-code (q-code A₁) (tt , tt , tt)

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

    Cx-code : body Cx ≡ R.app v1 v0
    Cx-code = app-code A₄ (Pi B₄ (universe c)) Cweak (q A₃) second-guard (qGuard A₃)
      v1 v0 Cweak-code (q-code A₃) (tt , tt , tt)

    third-guard : CxGuard
    third-guard = ranked-code-injective (tyOf Cx) (suc b , Pi B₃ (universe c))
      (cong (λ X → code (snd X)) (apply-type A₄ (Pi B₄ (universe c)) Cweak (q A₃) second-guard (qGuard A₃))
        ∙ return-q-code A₃ (Pi B₄ (universe c))
        ∙ cong (R.rename Codes.collapse)
          (Pi-code B₄ (universe c) ∙ cong₂ R.pi B₄-code (universe-code c))
        ∙ sym (Pi-code B₃ (universe c) ∙ cong₂ R.pi B₃-code (universe-code c)))

    B₅-code : code B₅ ≡ R.app v3 v1
    B₅-code = weaken-code B₃ B₃ ∙ cong R.shift B₃-code

    CxWeak-code : body CxWeak ≡ R.app v2 v1
    CxWeak-code = weaken-body B₃ Cx ∙ cong R.shift Cx-code

    fourth-guard : CxWeakGuard
    fourth-guard = ranked-code-injective (tyOf CxWeak) (suc b , Pi B₅ (universe c))
      (weaken-type-code B₃ Cx ∙ cong (λ X → R.shift (code (snd X))) third-guard
        ∙ cong R.shift (Pi-code B₃ (universe c) ∙ cong₂ R.pi B₃-code (universe-code c))
        ∙ sym (Pi-code B₅ (universe c) ∙ cong₂ R.pi B₅-code (universe-code c)))

    Cxy-code : body Cxy ≡ R.app (R.app v2 v1) v0
    Cxy-code = app-code B₅ (universe c) CxWeak (q B₃) fourth-guard (qGuard B₃)
      (R.app v2 v1) v0 CxWeak-code (q-code B₃) ((tt , tt , tt) , tt , tt)

    F-code : code F ≡ R.pi v2 (R.pi (R.app v2 v0) (R.app (R.app v2 v1) v0))
    F-code = Pi-code A₃ _ ∙ cong₂ R.pi A₃-code
      (Pi-code B₃ _ ∙ cong₂ R.pi B₃-code
        (El-code c Cxy (universe-type B₅ c CxWeak (q B₃) fourth-guard (qGuard B₃)) ∙ Cxy-code))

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

    gxGuard : tyOf gx ≡ (b , subTy BxDiag id)
    gxGuard = apply-type A₈ B₈ gFun (q A₇) fifth-guard (qGuard A₇)
      ∙ cong (λ T → b , T) (sym (ty-id BxDiag))

    BxDiag-code : code BxDiag ≡ R.app v4 v0
    BxDiag-code = return-q-code A₇ B₈ ∙ cong (R.rename Codes.collapse) B₈-code

    gx-code : body gx ≡ R.app v1 v0
    gx-code = app-code A₈ B₈ gFun (q A₇) fifth-guard (qGuard A₇)
      v1 v0 gFun-code (q-code A₇) (tt , tt , tt)

    cx-code : body cx ≡ R.app v3 v0
    cx-code = app-code A₈ (Pi B₈ (universe c)) cFun (q A₇) sixth-guard (qGuard A₇)
      v3 v0 cFun-code (q-code A₇) (tt , tt , tt)

    seventh-guard : DiagCxGuard
    seventh-guard = ranked-code-injective (tyOf cx) (suc b , Pi BxDiag (universe c))
      (cong (λ X → code (snd X)) (apply-type A₈ (Pi B₈ (universe c)) cFun (q A₇) sixth-guard (qGuard A₇))
        ∙ return-q-code A₇ (Pi B₈ (universe c))
        ∙ cong (R.rename Codes.collapse)
          (Pi-code B₈ (universe c) ∙ cong₂ R.pi B₈-code (universe-code c))
        ∙ sym (Pi-code BxDiag (universe c) ∙ cong₂ R.pi BxDiag-code (universe-code c)))

    result-code : code resultType ≡ R.app (R.app v3 v0) (R.app v1 v0)
    result-code = El-code c cxgx (universe-type BxDiag c cx gx seventh-guard gxGuard)
      ∙ app-code BxDiag (universe c) cx gx seventh-guard gxGuard
        (R.app v3 v0) (R.app v1 v0) cx-code gx-code ((tt , tt , tt) , (tt , tt , tt) , tt)

    type-code : code value ≡ Raw.SType a b c
    type-code = Pi-code (universe a) _ ∙ cong₂ R.pi (universe-code a)
      (Pi-code BCode _ ∙ cong₂ R.pi BCode-code
        (Pi-code CCode _ ∙ cong₂ R.pi CCode-code
          (Pi-code F _ ∙ cong₂ R.pi F-code
            (Pi-code G _ ∙ cong₂ R.pi G-code
              (Pi-code A₇ resultType ∙ cong₂ R.pi A₇-code result-code)))))

    agrees : value ≡ N.ty (Atoms.SType (N.rawCon Γ) a b c)
    agrees = cong (N.ty {Γ} {Raw.sRank a b c})
      (NF.nf-path {Γ = Native.context (N.rawCon Γ)} {A = R.U (Raw.sRank a b c)}
        {t = N.rawTy value} {u = Atoms.SType (N.rawCon Γ) a b c} type-code)


  -- Specialize only the proved comparison, leaving all computational fields
  -- of Type transparent and independent of the guard/code-law histories.
  module Agreement (codes : Codes.CodeLaws model) (Γ : N.Con) (a b c : Nat) where
    abstract
      original : Type.value Γ a b c ≡ N.ty (Atoms.SType (N.rawCon Γ) a b c)
      original = Literal.agrees (AdaptedCodes.adapt model decoder codes) Γ a b c
