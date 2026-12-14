{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedModelProductLaw where

-- Exact product equations for normal semantic application, with arbitrary
-- certificates. Native typing and code comparisons are kept independent of
-- the decoded proof records until the final literal-interface instance.
open import PTSPrelude
open import BoundedReduction
open import NativeTyping
open import NativeInversion using (beta-path)
open import NativeAlgebra using (beta-app; beta-pi)
open import NativeConfluence using (steps-beta)
open import NativeSubstitution using (weakening)
open import NormalizedFamilies
import NativeCombinators as Native
import NormalizedInference as I
import NormalizedNaturalModel as M
import NormalizedModelComprehension as C
import NormalizedModelCoherence as A
import NormalizedModelBeta as B
import NormalizedModelProduct as P
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT

abstract
  open-typing : {n : Nat} (Γ : Context n) (D Y : Term n) (b : Nat)
    → ∥ Typ Γ Y (pi D (U b)) ∥₁
    → ∥ Typ (extend Γ D) (app (shift Y) (var fzero)) (U b) ∥₁
  open-typing Γ D Y b = PT.map
    (λ p → application (weakening p) (lookup-var fzero))

  universe-guard : (Γ : M.Con) (r : Nat) (t : Term (M.length Γ))
    (u : M.Tm Γ) → ∥ Typ (M.context Γ) t (U r) ∥₁
    → ∥ Beta t (I.body u) ∥₁
    → M.tyOf {Γ} u ≡ (zero , M.universe {Γ} r)
  universe-guard Γ r t u p e = B.typed-guard {Γ} (M.universe {Γ} r) u
    (PT.rec squash₁ (λ q → B.normal-typing {Γ} u q e) p)

  family-typing : (Γ : M.Con) {a b : Nat} (D : M.Ty Γ a)
    (Y : M.Tm Γ)
    → M.tyOf {Γ} Y ≡ (suc a , M.Pi {Γ} D (M.universe {M.ext Γ D} b))
    → ∥ Typ (M.context Γ) (I.body Y) (pi (term D) (U b)) ∥₁
  family-typing Γ {b = b} D Y p =
    typed (M.at {Γ = Γ} (M.Pi {Γ} D (M.universe {M.ext Γ D} b)) (Y , p))

  product-code : {n : Nat} (a b : Nat) (D Y R : Term n) (F : Term (suc n))
    → Normal D → Normal R → Normal F
    → ∥ Beta (app (app (Native.P a b) D) Y) R ∥₁
    → ∥ Beta (app (shift Y) (var fzero)) F ∥₁
    → R ≡ pi D F
  product-code a b D Y R F nD nR nF e f = normal-equal
    {t = R} {u = pi D F} nR (nD , nF)
    (PT.rec2 squash₁ (λ p q → ∣ beta-trans (beta-sym p)
      (beta-trans (steps-beta (Native.P-beta a b D Y))
        (beta-pi beta-refl q)) ∣₁) e f)

  decode-product : (Γ : M.Con) (a b : Nat) (D : M.Ty Γ a)
    (v : M.Tm Γ) (z : M.Tm (M.ext Γ D))
    (p : M.tyOf {Γ} v ≡ (zero , M.universe {Γ} (max (suc a) b)))
    (q : M.tyOf {M.ext Γ D} z ≡ (zero , M.universe {M.ext Γ D} b))
    → I.body v ≡ pi (term D) (I.body z)
    → M.El {Γ} (max (suc a) b) v p ≡ M.Pi {Γ} D (M.El {M.ext Γ D} b z q)
  decode-product Γ a b D v z p q e = nf-path
    {Γ = M.context Γ} {A = U (max (suc a) b)}
    {t = M.El {Γ} (max (suc a) b) v p}
    {u = M.Pi {Γ} D (M.El {M.ext Γ D} b z q)} e

-- The normal domain, family and opened terms are independent parameters.
-- The two code paths are ordinary substitution/variable laws, not a premise
-- asserting the product equation or a desired application result guard.
module Opening (Γ : M.Con) {a b : Nat} (D : M.Ty Γ a) (Y : M.Tm Γ)
  (pY : ∥ Typ (M.context Γ) (I.body Y) (pi (term D) (U b)) ∥₁)
  (w q : M.Tm (M.ext Γ D))
  (ew : I.body w ≡ shift (I.body Y)) (eq : I.body q ≡ var fzero) where

  Δ : M.Con
  Δ = M.ext Γ D

  abstract
    source-typed : ∥ Typ (M.context Δ) (app (I.body w) (I.body q)) (U b) ∥₁
    source-typed = subst (λ t → ∥ Typ (M.context Δ) t (U b) ∥₁)
      (sym (cong₂ app ew eq)) (open-typing (M.context Γ) (term D) (I.body Y) b pY)

    certificate : A.Ap {Δ} w q
    certificate = PT.rec (A.ap-isProp {Δ} {w} {q})
      (B.application-certificate {Δ} w q) source-typed

    sound : (d : A.Ap {Δ} w q)
      → ∥ Beta (app (shift (I.body Y)) (var fzero)) (I.body (A.runAp {Δ} d)) ∥₁
    sound d = PT.map (λ p → beta-trans
      (beta-path (sym (cong₂ app ew eq))) p) (A.runAp-sound {Δ} d)

    guard : (d : A.Ap {Δ} w q) → A.apTy {Δ} d ≡ (zero , M.universe {Δ} b)
    guard d = sym (A.ap-type {Δ} d) ∙ universe-guard Δ b
      (app (I.body w) (I.body q)) (A.runAp {Δ} d) source-typed (A.runAp-sound {Δ} d)

-- This core uses only an ordinary domain code equality and original typing.
-- The final instance below derives both from the literal interface guards.
module Product (Γ : M.Con) (a b : Nat) (D : M.Ty Γ a)
  (X Y H : M.Tm Γ) (eX : I.body X ≡ term D) (eH : I.body H ≡ Native.P a b)
  (pY : ∥ Typ (M.context Γ) (I.body Y) (pi (term D) (U b)) ∥₁)
  (dX : A.Ap {Γ} H X) (dY : A.Ap {Γ} (A.runAp {Γ} dX) Y)
  (w q : M.Tm (M.ext Γ D))
  (ew : I.body w ≡ shift (I.body Y)) (eq : I.body q ≡ var fzero) where

  module Open = Opening Γ {a} {b} D Y pY w q ew eq
  open Open public using (certificate; guard)

  r : Nat
  r = max (suc a) b

  abstract
    source-typed : ∥ Typ (M.context Γ)
      (app (app (Native.P a b) (term D)) (I.body Y)) (U r) ∥₁
    source-typed = PT.rec2 squash₁ (λ p q →
      ∣ application (application (Native.P-typed (M.context Γ) a b) p) q ∣₁)
      (typed D) pY

    sound : ∥ Beta (app (app (Native.P a b) (term D)) (I.body Y))
      (I.body (A.runAp {Γ} dY)) ∥₁
    sound = B.application-sound {Γ} dY
      (B.application-sound {Γ} dX ∣ beta-path (sym eH) ∣₁ ∣ beta-path (sym eX) ∣₁)
      ∣ beta-refl ∣₁

    result-guard : A.apTy {Γ} dY ≡ (zero , M.universe {Γ} r)
    result-guard = sym (A.ap-type {Γ} dY) ∙ universe-guard Γ r
      (app (app (Native.P a b) (term D)) (I.body Y))
      (A.runAp {Γ} dY) source-typed sound

    beta-P : (d : A.Ap {M.ext Γ D} w q)
      (p : A.apTy {M.ext Γ D} d ≡ (zero , M.universe {M.ext Γ D} b))
      (s : A.apTy {Γ} dY ≡ (zero , M.universe {Γ} r))
      → P.ElApp {Γ} dY r s ≡ M.Pi {Γ} D (P.ElApp {M.ext Γ D} d b p)
    beta-P d p s = decode-product Γ a b D
      (A.runAp {Γ} dY) (A.runAp {M.ext Γ D} d)
      (A.ap-type {Γ} dY ∙ s) (A.ap-type {M.ext Γ D} d ∙ p)
      (product-code a b (term D) (I.body Y)
        (I.body (A.runAp {Γ} dY)) (I.body (A.runAp {M.ext Γ D} d))
        (normal D) (I.body-normal (A.runAp {Γ} dY))
        (I.body-normal (A.runAp {M.ext Γ D} d)) sound (Open.sound d))

-- Specialize weakening before substituting a decoded domain record.
module Literal (Γ : M.Con) (a b : Nat) (D : M.Ty Γ a)
  (X Y H : M.Tm Γ) (eX : I.body X ≡ term D) (eH : I.body H ≡ Native.P a b)
  (pY : ∥ Typ (M.context Γ) (I.body Y) (pi (term D) (U b)) ∥₁)
  (dX : A.Ap {Γ} H X) (dY : A.Ap {Γ} (A.runAp {Γ} dX) Y) where

  weakened : M.Tm (M.ext Γ D)
  weakened = M.subTm {M.ext Γ D} {Γ} Y (P.wk {Γ} D)

  fresh : M.Tm (M.ext Γ D)
  fresh = C.q {Γ} D

  module Law = Product Γ a b D X Y H eX eH pY dX dY
    weakened fresh (P.weaken-code {Γ} D Y) refl
  open Law public using (certificate; guard; result-guard; beta-P)

-- Literal weakened P, literal fstS-id weakening, and literal sndS-id variable.
module Instance (Γ : M.Con) (a b : Nat) (X : M.Tm Γ)
  (pX : M.tyOf {Γ} X ≡ (zero , M.universe {Γ} a))
  (dX : A.Ap {Γ} (P.Instance.head Γ a b X pX) X) (Y : M.Tm Γ)
  (dY : A.Ap {Γ} (A.runAp {Γ} dX) Y) where

  module Input = P.Instance Γ a b X pX

  module Law = Literal Γ a b Input.D X Y Input.head refl Input.head-code
    (family-typing Γ {a} {b} Input.D Y (Input.family-guard dX Y dY)) dX dY
  open Law public using (weakened; fresh; certificate; guard; result-guard; beta-P)
