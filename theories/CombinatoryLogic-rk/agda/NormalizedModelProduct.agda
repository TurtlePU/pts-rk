{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedModelProduct where

-- Product application classifiers in the common native normal model.
-- Weakening is literally fstS id; both hidden family ranks are recovered.
open import PTSPrelude
open import BoundedReduction
open import NativeTyping
open import NativeInversion using (beta-path)
open import NativeAlgebra using (replace-renaming; beta-app; beta-pi)
open import NativeConfluence using (steps-beta)
open import NativeSubstitution using (weakening)
open import NormalizedFamilies
import NativeCombinators as Native
import NormalizedComprehension as NC
import NormalizedInference as I
import NormalizedNaturalModel as M
import NormalizedModelAtoms as Atoms
import NormalizedModelComprehension as C
import NormalizedModelCoherence as A
import NormalizedModelBeta as B
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT

wk : {Γ : M.Con} {r : Nat} (D : M.Ty Γ r) → M.Sub (M.ext Γ D) Γ
wk {Γ} D = C.fstS {M.ext Γ D} {Γ} {A = D} (M.id {Γ = M.ext Γ D})

weaken-code : {Γ : M.Con} {r : Nat} (D : M.Ty Γ r) (t : M.Tm Γ)
  → I.body (M.subTm {M.ext Γ D} {Γ} t (wk {Γ} D)) ≡ shift (I.body t)
weaken-code {Γ} D t = normal-equal
  (I.body-normal (M.subTm {M.ext Γ D} {Γ} t (wk {Γ} D)))
  (NC.normal-renaming fsuc (I.body t) (I.body-normal t))
  (PT.map (λ p → beta-trans (beta-sym p)
    (beta-path (replace-renaming fsuc (I.body t))))
    (M.subTm-sound {M.ext Γ D} {Γ} t (wk {Γ} D)))

ElApp : {Γ : M.Con} {f x : M.Tm Γ} (d : A.Ap {Γ} f x) (r : Nat)
  → A.apTy {Γ} d ≡ (zero , M.universe {Γ} r) → M.Ty Γ r
ElApp {Γ} d r p = M.El {Γ} r (A.runAp {Γ} d) (A.ap-type {Γ} d ∙ p)

private
  universe-guard : {Γ : M.Con} (r : Nat) {t : Term (M.length Γ)}
    (u : M.Tm Γ) → ∥ Typ (M.context Γ) t (U r) ∥₁
    → ∥ Beta t (I.body u) ∥₁
    → M.tyOf {Γ} u ≡ (zero , M.universe {Γ} r)
  universe-guard {Γ} r u p e = B.typed-guard {Γ} (M.universe {Γ} r) u
    (PT.rec squash₁ (λ q → B.normal-typing {Γ} u q e) p)

module Instance (Γ : M.Con) (a b : Nat) (X : M.Tm Γ)
  (pX : M.tyOf {Γ} X ≡ (zero , M.universe {Γ} a)) where

  D : M.Ty Γ a
  D = M.El {Γ} a X pX

  ΓD : M.Con
  ΓD = M.ext Γ D

  head : M.Tm Γ
  head = M.subTm {Γ} {M.ε} (fst (Atoms.P M.ε a b)) (C.eps {Γ})

  head-code : I.body head ≡ Native.P a b
  head-code = cong I.body (Atoms.P-natural {Γ} {M.ε} (C.eps {Γ}) a b)

  Family : M.Ty Γ (suc a)
  Family = M.Pi {Γ} D (M.universe {ΓD} b)

  Parameters : A.Parameters Γ
  Parameters = ((suc a , Family) , (zero , M.universe {M.ext Γ Family} (max (suc a) b)))

  first-sound : (dX : A.Ap {Γ} head X)
    → ∥ Beta (app (Native.P a b) (I.body X)) (I.body (A.runAp {Γ} dX)) ∥₁
  first-sound dX = PT.map (λ p → beta-trans
    (beta-app (beta-path (sym head-code)) beta-refl) p) (A.runAp-sound {Γ} dX)

  abstract
    first-guard : (dX : A.Ap {Γ} head X)
      → M.tyOf {Γ} (A.runAp {Γ} dX) ≡ A.productType {Γ} Parameters
    first-guard dX = B.typed-guard {Γ} (snd (A.productType {Γ} Parameters))
      (A.runAp {Γ} dX) (PT.rec squash₁
        (λ p → B.normal-typing {Γ} (A.runAp {Γ} dX)
          (application (Native.P-typed (M.context Γ) a b) p) (first-sound dX))
        (typed D))

    -- The SECOND certificate determines the family's actual dependent type.
    -- No assumed P result type or guessed product parameters are needed.
    family-guard : (dX : A.Ap {Γ} head X) (Y : M.Tm Γ)
      (dY : A.Ap {Γ} (A.runAp {Γ} dX) Y)
      → M.tyOf {Γ} Y ≡ (suc a , Family)
    family-guard dX Y dY = A.argumentType dY ∙ cong fst
      (A.product-injective {Γ} (A.parameters dY) Parameters
        (sym (A.functionType dY) ∙ first-guard dX))
