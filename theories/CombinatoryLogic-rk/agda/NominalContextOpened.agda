{-# OPTIONS --cubical --safe --guardedness #-}
module NominalContextOpened where
open import PTSPrelude
open import Cubical.Foundations.Prelude using (substRefl)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import Cubical.HITs.PropositionalTruncation as PT
import FiniteSyntax as F
import BoundedReduction as R
import NativeTyping as Native
import NativeInversion as Inversion
import NominalModel as Model
import NominalModelApplication as Application
import NominalModelCodes as Codes
import NominalTotalDecoder as Decoder
import NominalContextAtomRecipes as Recipes
import NominalTupleApplication as Tuples
open import NominalStructure using (body)

module Laws (model : Model.Model) (decoder : Decoder.TotalDecoder model)
  (application : Application.Application model) (codes : Codes.CodeLaws model) where
  private
    module M = Model.Model model
    module A = Recipes.Recipes model decoder
    module C = Tuples.Chains model application
    module Code = Codes.CodeLaws codes

  fresh : {Γ : M.Con} {r : Nat} (T : M.Ty Γ r) → M.Tm (M.ext Γ T)
  fresh {Γ} {r} T = M.sndS {M.ext Γ T} {Γ} {r} {T}
    (subst (M.Sub (M.ext Γ T)) (sym refl) (M.id {M.ext Γ T}))
  one : {Γ : M.Con} → M.Tm Γ → F.Fin 1 → M.Tm Γ
  one t i = R.caseFin i t (λ ())

  abstract
    weak-code : {Γ : M.Con} {r : Nat} (T : M.Ty Γ r) (t : M.Tm Γ)
      → body (M.subTm {M.ext Γ T} {Γ} t (A.weak {Γ} {r} T)) ≡ R.shift (body t)
    weak-code {Γ} {r} T t = cong (λ σ → body (M.subTm {M.ext Γ T} {Γ} t σ))
      (A.weak-agrees {Γ} {r} T) ∙ Code.weaken-body {Γ} {r} T t

    fresh-code : {Γ : M.Con} {r : Nat} (T : M.Ty Γ r) → body (fresh T) ≡ R.var F.fzero
    fresh-code {Γ} {r} T = cong (λ σ → body (M.sndS {M.ext Γ T} {Γ} {r} {T} σ))
      (substRefl {B = M.Sub (M.ext Γ T)} (M.id {M.ext Γ T})) ∙ Code.q-code {Γ} {r} T

    opened : {Γ : M.Con} {r : Nat} (T : M.Ty Γ r) (t : M.Tm Γ)
      (out : M.Tm (M.ext Γ T))
      → C.Chain 1 (M.subTm {M.ext Γ T} {Γ} t (A.weak {Γ} {r} T)) (one (fresh T)) out
      → ∥ Native.Beta (body out) (R.app (R.shift (body t)) (R.var F.fzero)) ∥₁
    opened {Γ} {r} T t out edge = PT.map
      (λ e → Native.beta-trans (Native.beta-sym e)
        (Inversion.beta-path (cong₂ R.app (weak-code T t) (fresh-code T))))
      (C.chain-sound 1 (M.subTm {M.ext Γ T} {Γ} t (A.weak {Γ} {r} T)) (one (fresh T)) out edge)
