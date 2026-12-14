{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedModelApplication where

-- The normal model's dependent result is the literal QIIRT singleton
-- substitution, including arbitrary valid identity-substituted guards.
open import PTSPrelude
open import BoundedReduction hiding (app; single)
open import NativeTyping using (beta-sym; beta-trans)
open import NormalizedFamilies
import NormalizedNaturalModel as M
import NormalizedModelComprehension as C
import NormalizedModelCoherence as A
import NormalizedProducts as P
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT

appType-pair : {Γ : M.Con} {a b : Nat}
  (T : M.Ty Γ a) (B : M.Ty (M.ext Γ T) b) (x : M.Tm Γ)
  (p : M.tyOf {Γ} x ≡ (a , T))
  (q : M.tyOf {Γ} x ≡ (a , M.subTy {Γ} {Γ} T (M.id {Γ = Γ})))
  → M.appType {Γ} T B (x , p)
    ≡ M.subTy {Γ} {M.ext Γ T} B
      (C.pair {Γ} {Γ} {A = T} (M.id {Γ = Γ}) x q)
appType-pair {Γ} {a} {b} T B x p q = nf-path
  {Γ = M.context Γ} {A = U b} {t = left} {u = right}
  (normal-equal {t = term left} {u = term right} (normal left) (normal right)
    (PT.rec2 squash₁ (λ e f → ∣ beta-trans (beta-sym e) f ∣₁)
      (P.appType-sound {a = a} {b = b} {Γ = M.context Γ}
        (M.wellformed Γ) T B (M.at {Γ = Γ} T (x , p)))
      (pullTy-sound (M.wellformed Γ)
        (C.pair {Γ} {Γ} {A = T} (M.id {Γ = Γ}) x q) B)))
  where
  left : M.Ty Γ b
  left = M.appType {Γ} T B (x , p)
  right : M.Ty Γ b
  right = M.subTy {Γ} {M.ext Γ T} B
    (C.pair {Γ} {Γ} {A = T} (M.id {Γ = Γ}) x q)

appType-single : {Γ : M.Con} {a b : Nat}
  (T : M.Ty Γ a) (B : M.Ty (M.ext Γ T) b) (x : M.TmAt Γ T)
  → M.appType {Γ} T B x
    ≡ M.subTy {Γ} {M.ext Γ T} B (C.single {Γ} T x)
appType-single {Γ} {a} T B (x , p) = appType-pair {Γ} T B x p
  (p ∙ cong (λ V → a , V) (sym (M.ty-id {Γ} T)))

-- The primitive point operation has the exact source signature. Its
-- computed type is proved equal to the source formula, not assumed.
app-guarded : {Γ : M.Con} {a b : Nat}
  (T : M.Ty Γ a) (B : M.Ty (M.ext Γ T) b) (f x : M.Tm Γ)
  → M.tyOf {Γ} f ≡ (max (suc a) b , M.Pi {Γ} T B)
  → M.tyOf {Γ} x ≡ (a , M.subTy {Γ} {Γ} T (M.id {Γ = Γ}))
  → M.Tm Γ
app-guarded {Γ} T B f x pf px = A.runAp {Γ}
  (A.from-primitive-guards {Γ} T B f x pf px)

app-guarded-type : {Γ : M.Con} {a b : Nat}
  (T : M.Ty Γ a) (B : M.Ty (M.ext Γ T) b) (f x : M.Tm Γ)
  (pf : M.tyOf {Γ} f ≡ (max (suc a) b , M.Pi {Γ} T B))
  (px : M.tyOf {Γ} x ≡ (a , M.subTy {Γ} {Γ} T (M.id {Γ = Γ})))
  → M.tyOf {Γ} (app-guarded {Γ} T B f x pf px)
    ≡ (b , M.subTy {Γ} {M.ext Γ T} B
      (C.pair {Γ} {Γ} {A = T} (M.id {Γ = Γ}) x px))
app-guarded-type {Γ} {a} {b} T B f x pf px =
  A.ap-type {Γ} (A.from-primitive-guards {Γ} T B f x pf px)
  ∙ cong (λ V → b , V) (appType-pair {Γ} T B x
      (px ∙ cong (λ V → a , V) (M.ty-id {Γ} T)) px)
