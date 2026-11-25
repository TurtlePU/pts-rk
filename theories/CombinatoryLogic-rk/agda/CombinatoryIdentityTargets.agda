{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryIdentityTargets where

-- Explicit endpoint children express exactly the old identity beta law.
-- No additional contraction or alternative endpoint is admitted.
open import PTSPrelude
open import Cubical.Data.Sigma using (_×_)
import StrongCombinatory as C

module Identity {Γ : C.Con} (a : Nat)
  (sp : C.Spine (C.subTm (C.I1 a) (C.eps {Γ = Γ})) 1)
  (x : C.Tm Γ) (dx : C.Ap (C.run sp) x) (p : C.apTy dx ≡ C.tyOf x) where
  exact : {u v : C.Tm Γ} → C.I1Target a sp x dx p u v
    → (u ≡ C.runAp dx) × (v ≡ x)
  exact C.i1-target = refl , refl

  derived : (u v : C.Tm Γ) → C.I1Target a sp x dx p u v → u ≡ v
  derived u v C.i1-target = C.beta-I1 a sp x dx p

  agrees : (u v : C.Tm Γ) (c : C.I1Target a sp x dx p u v)
    (h : C.tyOf u ≡ C.tyOf v)
    → C.beta-I1-guarded a sp x dx p u v c h ≡ derived u v c
  agrees u v c h = C.setTm u v (C.beta-I1-guarded a sp x dx p u v c h) (derived u v c)
