{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryFiniteBetaTargets where

-- Finite singleton elimination recovers precisely the original fixed-head
-- beta endpoints; path truncation identifies each primitive with its wrapper.
open import PTSPrelude
open import Cubical.Data.Sigma using (_×_)
import StrongCombinatory as C
open import CombinatoryIdentityTargets public

module K {Γ : C.Con} (a b : Nat)
  (sp : C.Spine (C.subTm (C.K-atom a b) (C.eps {Γ = Γ})) 2)
  (x y : C.Tm Γ) (dx : C.Ap (C.run sp) x) (dy : C.Ap (C.runAp dx) y)
  (p : C.apTy dy ≡ C.tyOf x) where
  exact : {u v : C.Tm Γ} → C.KTarget a b sp x y dx dy p u v
    → (u ≡ C.runAp dy) × (v ≡ x)
  exact C.k-beta-target = refl , refl
  derived : (u v : C.Tm Γ) → C.KTarget a b sp x y dx dy p u v → u ≡ v
  derived u v C.k-beta-target = C.beta-K a b sp x y dx dy p
  agrees : (u v : C.Tm Γ) (c : C.KTarget a b sp x y dx dy p u v)
    (h : C.tyOf u ≡ C.tyOf v)
    → C.beta-K-guarded a b sp x y dx dy p u v c h ≡ derived u v c
  agrees u v c h = C.setTm u v (C.beta-K-guarded a b sp x y dx dy p u v c h) (derived u v c)

module S {Γ : C.Con} (a b c : Nat) (guards : C.Template.Guards a b c)
  (sp : C.Spine (C.subTm (C.S-guarded a b c guards) (C.eps {Γ = Γ})) 3)
  (f g x : C.Tm Γ) (df : C.Ap (C.run sp) f) (dg : C.Ap (C.runAp df) g)
  (dx : C.Ap (C.runAp dg) x) (fx : C.Ap f x) (gx : C.Ap g x)
  (fxgx : C.Ap (C.runAp fx) (C.runAp gx)) (p : C.apTy dx ≡ C.apTy fxgx) where
  exact : {u v : C.Tm Γ} → C.STarget a b c guards sp f g x df dg dx fx gx fxgx p u v
    → (u ≡ C.runAp dx) × (v ≡ C.runAp fxgx)
  exact (C.s-beta-target-with head′ cert) = refl , refl
  derived : (u v : C.Tm Γ) → C.STarget a b c guards sp f g x df dg dx fx gx fxgx p u v → u ≡ v
  derived u v (C.s-beta-target-with head′ cert) = C.beta-S a b c guards sp f g x df dg dx fx gx fxgx p
  agrees : (u v : C.Tm Γ) (target : C.STarget a b c guards sp f g x df dg dx fx gx fxgx p u v)
    (h : C.tyOf u ≡ C.tyOf v)
    → C.beta-S-guarded a b c guards sp f g x df dg dx fx gx fxgx p u v target h ≡ derived u v target
  agrees u v target h = C.setTm u v
    (C.beta-S-guarded a b c guards sp f g x df dg dx fx gx fxgx p u v target h) (derived u v target)

module I7 {Γ : C.Con} (a b : Nat)
  (sp : C.Spine (C.subTm (C.I7 a b) (C.eps {Γ = Γ})) 1)
  (x : C.Tm Γ) (dx : C.Ap (C.run sp) x) (p : C.apTy dx ≡ C.tyOf (C.univ b)) where
  exact : {u v : C.Tm Γ} → C.I7Target a b sp x dx p u v
    → (u ≡ C.runAp dx) × (v ≡ C.univ b)
  exact C.i7-beta-target = refl , refl
  derived : (u v : C.Tm Γ) → C.I7Target a b sp x dx p u v → u ≡ v
  derived u v C.i7-beta-target = C.beta-I7 a b sp x dx p
  agrees : (u v : C.Tm Γ) (c : C.I7Target a b sp x dx p u v)
    (h : C.tyOf u ≡ C.tyOf v)
    → C.beta-I7-guarded a b sp x dx p u v c h ≡ derived u v c
  agrees u v c h = C.setTm u v (C.beta-I7-guarded a b sp x dx p u v c h) (derived u v c)
