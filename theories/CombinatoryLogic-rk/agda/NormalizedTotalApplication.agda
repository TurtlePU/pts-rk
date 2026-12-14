{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedTotalApplication where
open import PTSPrelude
import BoundedReduction as Raw
open import NativeTyping using (Typ; application; beta-trans; beta-sym)
open import NativeConfluence using (steps-beta)
import NativeBidirectional as Infer
import NormalizedNaturalModel as M
import NormalizedModelCoherence as A
import NormalizedModelApplication as Guarded
import NormalizedInference as I
import NormalizedFamilies as F
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.Data.Empty as Empty

-- The point depends only on its two original native normal inputs. The
-- checker constructs ORIGINAL Typ evidence; rejected (invalid) inputs use
-- a fixed original universe inhabitant. Valid guarded calls never reject.
select : {Γ : M.Con} (f x : M.Tm Γ)
  → Infer.Result (M.context Γ) (Raw.app (I.body f) (I.body x)) → M.Tm Γ
select {Γ} f x (Infer.accepts p) = I.normalizeTm (M.wellformed Γ) (Infer.subject-typed p)
select {Γ} f x (Infer.rejects bad) = M.univ {Γ} zero

apply : {Γ : M.Con} → M.Tm Γ → M.Tm Γ → M.Tm Γ
apply {Γ} f x = select {Γ} f x
  (Infer.infer (M.context Γ) (M.wellformed Γ) (Raw.app (I.body f) (I.body x)))

abstract
  original-application : {Γ : M.Con} {f x : M.Tm Γ} (d : A.Ap {Γ} f x)
    → ∥ Typ (M.context Γ) (Raw.app (I.body f) (I.body x))
      (Raw.substitute (F.term (A.codomain d)) (I.body x)) ∥₁
  original-application {Γ} {f} {x} d = PT.rec2 squash₁
    (λ hf hx → ∣ application hf hx ∣₁)
    (F.typed (M.at {Γ = Γ} (M.Pi {Γ} (A.domain d) (A.codomain d)) (f , A.functionType d)))
    (F.typed (M.at {Γ = Γ} (A.domain d) (x , A.argumentType d)))

  select-agrees : {Γ : M.Con} {f x : M.Tm Γ} (d : A.Ap {Γ} f x)
    (result : Infer.Result (M.context Γ) (Raw.app (I.body f) (I.body x)))
    → select {Γ} f x result ≡ A.runAp {Γ} d
  select-agrees {Γ} {f} {x} d (Infer.accepts p) = I.tm-path
    {Γ = M.context Γ}
    {t = I.normalizeTm (M.wellformed Γ) (Infer.subject-typed p)}
    {u = A.runAp {Γ} d}
    (F.normal-equal
      {t = I.body (I.normalizeTm (M.wellformed Γ) (Infer.subject-typed p))}
      {u = I.body (A.runAp {Γ} d)}
      (I.body-normal (I.normalizeTm (M.wellformed Γ) (Infer.subject-typed p)))
      (I.body-normal (A.runAp {Γ} d))
      (PT.map (λ q → beta-trans
        (beta-sym (steps-beta (I.normalizeTm-sound (M.wellformed Γ) (Infer.subject-typed p)))) q)
        (A.runAp-sound {Γ} d)))
  select-agrees {Γ} {f} {x} d (Infer.rejects bad) = Empty.rec
    (PT.rec Empty.isProp⊥ (λ p → bad p) (original-application {Γ} d))

  apply-agrees : {Γ : M.Con} {f x : M.Tm Γ} (d : A.Ap {Γ} f x)
    → apply {Γ} f x ≡ A.runAp {Γ} d
  apply-agrees {Γ} {f} {x} d = select-agrees {Γ} d
    (Infer.infer (M.context Γ) (M.wellformed Γ) (Raw.app (I.body f) (I.body x)))

  guarded-agrees : {Γ : M.Con} {a b : Nat}
    (D : M.Ty Γ a) (E : M.Ty (M.ext Γ D) b) (f x : M.Tm Γ)
    (pf : M.tyOf {Γ} f ≡ (max (suc a) b , M.Pi {Γ} D E))
    (px : M.tyOf {Γ} x ≡ (a , M.subTy {Γ} {Γ} D (M.id {Γ})))
    → apply {Γ} f x ≡ Guarded.app-guarded {Γ} D E f x pf px
  guarded-agrees {Γ} D E f x pf px = apply-agrees {Γ}
    (A.from-primitive-guards {Γ} D E f x pf px)
