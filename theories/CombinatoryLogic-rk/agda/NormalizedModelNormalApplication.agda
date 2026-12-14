{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedModelNormalApplication where

-- Normal applications are stored without re-running normalization. The
-- resulting value equals the actual common-model operation, with its full
-- computed classifier; only original typing and normality are used.
open import PTSPrelude
open import BoundedReduction
open import NativeTyping using (Typ; application)
open import NormalizedFamilies
import NormalizedInference as I
import NormalizedNaturalModel as M
import NormalizedModelComprehension as C
import NormalizedModelApplication as App
import NormalizedModelLogical as L
import NormalizedModelClassifierCodes as Codes
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT

module AtInputs (Γ : M.Con) {a b : Nat}
  (D : M.Ty Γ a) (E : M.Ty (M.ext Γ D) b) (f x : M.Tm Γ)
  (pf : M.tyOf {Γ} f ≡ (max (suc a) b , M.Pi {Γ} D E))
  (px : M.tyOf {Γ} x ≡ (a , M.subTy {Γ} {Γ} D (M.id {Γ = Γ})))
  (nt : Normal (app (I.body f) (I.body x))) where

  abstract
    value : M.Tm Γ
    value = I.normal-term (app (I.body f) (I.body x)) nt
      (PT.rec2 squash₁ (λ p q → ∣ substitute (term E) (I.body x) , application p q ∣₁)
        (typed (M.at {Γ = Γ} (M.Pi {Γ} D E) (f , pf)))
        (typed (M.at {Γ = Γ} D (x , px
          ∙ cong (λ T → a , T) (M.ty-id {Γ} D)))))

    code : I.body value ≡ app (I.body f) (I.body x)
    code = refl

    agrees : value ≡ App.app-guarded {Γ} D E f x pf px
    agrees = I.tm-path {Γ = M.context Γ}
      {t = value} {u = App.app-guarded {Γ} D E f x pf px}
      (sym (Codes.app-code Γ D E f x pf px (I.body f) (I.body x) refl refl nt))

    classifier : M.tyOf {Γ} value ≡ (b , M.subTy {Γ} {M.ext Γ D} E
      (C.pair {Γ} {Γ} {A = D} (M.id {Γ = Γ}) x px))
    classifier = cong (M.tyOf {Γ}) agrees ∙ App.app-guarded-type {Γ} D E f x pf px

module AtUniverse (Γ : M.Con) {a : Nat} (D : M.Ty Γ a) (r : Nat)
  (f x : M.Tm Γ)
  (pf : M.tyOf {Γ} f ≡ (suc a , M.Pi {Γ} D (M.universe {M.ext Γ D} r)))
  (px : M.tyOf {Γ} x ≡ (a , M.subTy {Γ} {Γ} D (M.id {Γ = Γ})))
  (nt : Normal (app (I.body f) (I.body x))) where
  open AtInputs Γ D (M.universe {M.ext Γ D} r) f x pf px nt public

  abstract
    at-universe : M.tyOf {Γ} value ≡ (zero , M.universe {Γ} r)
    at-universe = classifier ∙ cong (λ T → zero , T)
      (L.U-sub {Γ} {M.ext Γ D} (C.pair {Γ} {Γ} {A = D} (M.id {Γ = Γ}) x px) r)

    family : M.Ty Γ r
    family = M.El {Γ} r value at-universe

    family-code : term family ≡ app (I.body f) (I.body x)
    family-code = code

    family-agrees : family ≡ M.El {Γ} r
      (App.app-guarded {Γ} D (M.universe {M.ext Γ D} r) f x pf px)
      (Codes.appUType {Γ} D r f x pf px)
    family-agrees = nf-path {Γ = M.context Γ} {A = U r}
      {t = family} {u = M.El {Γ} r
        (App.app-guarded {Γ} D (M.universe {M.ext Γ D} r) f x pf px)
        (Codes.appUType {Γ} D r f x pf px)} (cong I.body agrees)
