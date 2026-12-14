{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDoubleVaryingAlgebra where

-- Finite native computations, transported to arbitrary opaque input terms.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralDoubleKApply as K
import NativeLiteralCatalogue as At
import NativeLiteralProgramSubstitution as Action
import NativeTyping as N
import NativeAlgebra as A
import NativeLiteralConstantDomain as CD
import BoundedReduction as R

at₂ : ∀ {n} → N.Term n → N.Term (suc (suc n))
at₂ h = R.app (R.app (R.shift (R.shift h)) (R.var (fsuc fzero))) (R.var fzero)
at₃ : ∀ {n} → N.Term n → N.Term (suc (suc (suc n)))
at₃ h = R.app (R.app (R.app (R.shift (R.shift (R.shift h))) (R.var (fsuc (fsuc fzero)))) (R.var (fsuc fzero))) (R.var fzero)

module Shape {n : Nat} (a b z t : Nat) where
  X : N.Term n
  X = R.U a
  Y : N.Term (suc n)
  Y = R.app (At.subject (At.I6 a b)) (R.var fzero)
  D : N.Term (suc n)
  D = R.pi (R.var fzero) (R.U b)
  apply₂ : N.Term n → N.Term n → N.Term n
  apply₂ f g = R.lam X (R.lam Y (R.app (at₂ f) (at₂ g)))
  classify₂ : N.Term n → N.Term n → N.Term n
  classify₂ C g = R.pi X (R.pi Y (R.app (at₂ C) (at₂ g)))
  prefix : At.Label → N.Term n → N.Term n → N.Term n
  prefix h Z T = apply₂ (K.map₂ a b (At.subject h) Z) T
  f-type : N.Term n → N.Term n → N.Term n
  f-type Z C = R.pi X (R.pi Y (R.pi (at₂ Z) (at₃ C)))
  c-type : N.Term n → Nat → N.Term n
  c-type Z r = R.pi X (R.pi Y (R.pi (at₂ Z) (R.U r)))
  hf : N.Term n → N.Term n → N.Term n
  hf Z C = R.lam X (R.pi Y (R.pi (at₂ Z) (at₃ C)))
  hc : N.Term n → Nat → N.Term n
  hc Z r = R.lam X (R.pi Y (R.pi (at₂ Z) (R.U r)))
  hg : N.Term n → N.Term n
  hg Z = R.lam X (R.pi Y (at₂ Z))
  value-type : N.Term n → N.Term n
  value-type Z = R.pi X (R.pi D (at₂ Z))
  g-type : N.Term n → N.Term n
  g-type Z = R.pi X (R.pi Y (at₂ Z))
  normal : N.Term n → N.Term n → N.Term n
  normal T v = R.lam X (R.lam D (R.lam (at₂ T) (R.shift (at₂ v))))

module Natural (a b z t : Nat) where
  at₂-replace : ∀ {m n} (σ : Fin m → N.Term n) (h : N.Term m)
    → R.replace (R.liftSubstitution (R.liftSubstitution σ)) (at₂ h) ≡ at₂ (R.replace σ h)
  at₂-replace σ h = cong (λ q → R.app (R.app q (R.var (fsuc fzero))) (R.var fzero)) (K.shift₂-replace σ h)
  at₃-replace : ∀ {m n} (σ : Fin m → N.Term n) (h : N.Term m)
    → R.replace (R.liftSubstitution (R.liftSubstitution (R.liftSubstitution σ))) (at₃ h) ≡ at₃ (R.replace σ h)
  at₃-replace σ h = cong (λ q → R.app (R.app (R.app q (R.var (fsuc (fsuc fzero)))) (R.var (fsuc fzero))) (R.var fzero)) (K.shift₃-replace σ h)
  apply₂ : ∀ {m n} (σ : Fin m → N.Term n) (f g : N.Term m)
    → R.replace σ (Shape.apply₂ a b z t f g) ≡ Shape.apply₂ a b z t (R.replace σ f) (R.replace σ g)
  apply₂ σ f g = cong (R.lam (R.U a)) (cong (R.lam (R.app (At.subject (At.I6 a b)) (R.var fzero)))
    (cong₂ R.app (at₂-replace σ f) (at₂-replace σ g)))
  classify₂ : ∀ {m n} (σ : Fin m → N.Term n) (f g : N.Term m)
    → R.replace σ (Shape.classify₂ a b z t f g) ≡ Shape.classify₂ a b z t (R.replace σ f) (R.replace σ g)
  classify₂ σ f g = cong (R.pi (R.U a)) (cong (R.pi (R.app (At.subject (At.I6 a b)) (R.var fzero)))
    (cong₂ R.app (at₂-replace σ f) (at₂-replace σ g)))
  map-head : ∀ {m n} (σ : Fin m → N.Term n) h (Z : N.Term m)
    → R.replace σ (K.map₂ a b (At.subject h) Z) ≡ K.map₂ a b (At.subject h) (R.replace σ Z)
  map-head σ h Z = K.map₂-replace σ a b (At.subject h) Z
    ∙ cong (λ h′ → K.map₂ a b h′ (R.replace σ Z)) (Action.atom-replace σ h)
  prefix : ∀ {m n} (σ : Fin m → N.Term n) h (Z T : N.Term m)
    → R.replace σ (Shape.prefix a b z t h Z T) ≡ Shape.prefix a b z t h (R.replace σ Z) (R.replace σ T)
  prefix σ h Z T = apply₂ σ (K.map₂ a b (At.subject h) Z) T
    ∙ cong (λ f → Shape.apply₂ a b z t f (R.replace σ T)) (map-head σ h Z)
  f-type : ∀ {m n} (σ : Fin m → N.Term n) (Z C : N.Term m)
    → R.replace σ (Shape.f-type a b z t Z C) ≡ Shape.f-type a b z t (R.replace σ Z) (R.replace σ C)
  f-type σ Z C = cong (R.pi (R.U a)) (cong (R.pi (R.app (At.subject (At.I6 a b)) (R.var fzero)))
    (cong₂ R.pi (at₂-replace σ Z) (at₃-replace σ C)))
  c-type : ∀ {m n} (σ : Fin m → N.Term n) (Z : N.Term m) r
    → R.replace σ (Shape.c-type a b z t Z r) ≡ Shape.c-type a b z t (R.replace σ Z) r
  c-type σ Z r = cong (R.pi (R.U a)) (cong (R.pi (R.app (At.subject (At.I6 a b)) (R.var fzero)))
    (cong (λ D → R.pi D (R.U r)) (at₂-replace σ Z)))
  hf : ∀ {m n} (σ : Fin m → N.Term n) (Z C : N.Term m)
    → R.replace σ (Shape.hf a b z t Z C) ≡ Shape.hf a b z t (R.replace σ Z) (R.replace σ C)
  hf σ Z C = cong (R.lam (R.U a)) (cong (R.pi (R.app (At.subject (At.I6 a b)) (R.var fzero)))
    (cong₂ R.pi (at₂-replace σ Z) (at₃-replace σ C)))
  hc : ∀ {m n} (σ : Fin m → N.Term n) (Z : N.Term m) r
    → R.replace σ (Shape.hc a b z t Z r) ≡ Shape.hc a b z t (R.replace σ Z) r
  hc σ Z r = cong (R.lam (R.U a)) (cong (R.pi (R.app (At.subject (At.I6 a b)) (R.var fzero)))
    (cong (λ D → R.pi D (R.U r)) (at₂-replace σ Z)))
  hg : ∀ {m n} (σ : Fin m → N.Term n) (Z : N.Term m)
    → R.replace σ (Shape.hg a b z t Z) ≡ Shape.hg a b z t (R.replace σ Z)
  hg σ Z = cong (R.lam (R.U a)) (cong (R.pi (R.app (At.subject (At.I6 a b)) (R.var fzero))) (at₂-replace σ Z))
  value-type : ∀ {m n} (σ : Fin m → N.Term n) (Z : N.Term m)
    → R.replace σ (Shape.value-type a b z t Z) ≡ Shape.value-type a b z t (R.replace σ Z)
  value-type σ Z = cong (R.pi (R.U a)) (cong (R.pi (R.pi (R.var fzero) (R.U b))) (at₂-replace σ Z))
  g-type : ∀ {m n} (σ : Fin m → N.Term n) (Z : N.Term m)
    → R.replace σ (Shape.g-type a b z t Z) ≡ Shape.g-type a b z t (R.replace σ Z)
  g-type σ Z = cong (R.pi (R.U a)) (cong (R.pi (R.app (At.subject (At.I6 a b)) (R.var fzero))) (at₂-replace σ Z))
  normal : ∀ {m n} (σ : Fin m → N.Term n) (T v : N.Term m)
    → R.replace σ (Shape.normal a b z t T v) ≡ Shape.normal a b z t (R.replace σ T) (R.replace σ v)
  normal σ T v = cong (R.lam (R.U a)) (cong (R.lam (R.pi (R.var fzero) (R.U b)))
    (cong₂ R.lam (at₂-replace σ T)
      (A.replace-shift (R.liftSubstitution (R.liftSubstitution σ)) (at₂ v) ∙ cong R.shift (at₂-replace σ v))))

module Equations {n : Nat} (a b z t : Nat) (Z T : N.Term n) where
  private module S = Shape {n} a b z t
  r5 = max (suc t) z
  C = S.prefix (At.K5 z t) Z T
  c-source = S.classify₂ (K.map₂ a b (At.subject (At.K17 z t r5)) Z) T
  c-target = S.c-type Z r5
  f-source = S.classify₂ (K.map₂ a b (At.subject (At.K4 z t)) Z) T
  f-target = S.f-type Z C
  hf-source = K.fold₂ a b (S.prefix (At.K4 z t) Z T)
  hf-target = S.hf Z C
  hc-source = K.fold₂ a b (S.prefix (At.K17 z t r5) Z T)
  hc-target = S.hc Z r5
  hg-source = K.fold₂ a b Z
  hg-target = S.hg Z
  g-source = S.value-type Z
  g-target = S.g-type Z
  source : N.Term n → N.Term n
  source v = S.apply₂ (S.prefix (At.K1 z t) Z T) v
  target : N.Term n → N.Term n
  target v = S.normal T v

module EquationNaturality (a b z t : Nat) where
  private module Q = Natural a b z t
  classify-head : ∀ {m n} (σ : Fin m → N.Term n) h (Z T : N.Term m)
    → R.replace σ (Shape.classify₂ a b z t (K.map₂ a b (At.subject h) Z) T)
      ≡ Shape.classify₂ a b z t (K.map₂ a b (At.subject h) (R.replace σ Z)) (R.replace σ T)
  classify-head σ h Z T = Q.classify₂ σ (K.map₂ a b (At.subject h) Z) T
    ∙ cong (λ f → Shape.classify₂ a b z t f (R.replace σ T)) (Q.map-head σ h Z)
  fold-prefix : ∀ {m n} (σ : Fin m → N.Term n) h (Z T : N.Term m)
    → R.replace σ (K.fold₂ a b (Shape.prefix a b z t h Z T))
      ≡ K.fold₂ a b (Shape.prefix a b z t h (R.replace σ Z) (R.replace σ T))
  fold-prefix σ h Z T = K.fold₂-replace σ a b (Shape.prefix a b z t h Z T)
    ∙ cong (K.fold₂ a b) (Q.prefix σ h Z T)
  c-source : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.c-source a b z t Z T) ≡ Equations.c-source a b z t (R.replace σ Z) (R.replace σ T)
  c-source σ Z T = classify-head σ (At.K17 z t (max (suc t) z)) Z T
  c-target : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.c-target a b z t Z T) ≡ Equations.c-target a b z t (R.replace σ Z) (R.replace σ T)
  c-target σ Z T = Q.c-type σ Z (max (suc t) z)
  f-source : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.f-source a b z t Z T) ≡ Equations.f-source a b z t (R.replace σ Z) (R.replace σ T)
  f-source σ Z T = classify-head σ (At.K4 z t) Z T
  f-target : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.f-target a b z t Z T) ≡ Equations.f-target a b z t (R.replace σ Z) (R.replace σ T)
  f-target σ Z T = Q.f-type σ Z (Shape.prefix a b z t (At.K5 z t) Z T)
    ∙ cong (Shape.f-type a b z t (R.replace σ Z)) (Q.prefix σ (At.K5 z t) Z T)
  hf-source : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.hf-source a b z t Z T) ≡ Equations.hf-source a b z t (R.replace σ Z) (R.replace σ T)
  hf-source σ Z T = fold-prefix σ (At.K4 z t) Z T
  hf-target : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.hf-target a b z t Z T) ≡ Equations.hf-target a b z t (R.replace σ Z) (R.replace σ T)
  hf-target σ Z T = Q.hf σ Z (Shape.prefix a b z t (At.K5 z t) Z T)
    ∙ cong (Shape.hf a b z t (R.replace σ Z)) (Q.prefix σ (At.K5 z t) Z T)
  hc-source : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.hc-source a b z t Z T) ≡ Equations.hc-source a b z t (R.replace σ Z) (R.replace σ T)
  hc-source σ Z T = fold-prefix σ (At.K17 z t (max (suc t) z)) Z T
  hc-target : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.hc-target a b z t Z T) ≡ Equations.hc-target a b z t (R.replace σ Z) (R.replace σ T)
  hc-target σ Z T = Q.hc σ Z (max (suc t) z)
  hg-source : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.hg-source a b z t Z T) ≡ Equations.hg-source a b z t (R.replace σ Z) (R.replace σ T)
  hg-source σ Z T = K.fold₂-replace σ a b Z
  hg-target : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.hg-target a b z t Z T) ≡ Equations.hg-target a b z t (R.replace σ Z) (R.replace σ T)
  hg-target σ Z T = Q.hg σ Z
  g-source : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.g-source a b z t Z T) ≡ Equations.g-source a b z t (R.replace σ Z) (R.replace σ T)
  g-source σ Z T = Q.value-type σ Z
  g-target : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.g-target a b z t Z T) ≡ Equations.g-target a b z t (R.replace σ Z) (R.replace σ T)
  g-target σ Z T = Q.g-type σ Z
  source : ∀ {m n} (σ : Fin m → N.Term n) (Z T v : N.Term m)
    → R.replace σ (Equations.source a b z t Z T v) ≡ Equations.source a b z t (R.replace σ Z) (R.replace σ T) (R.replace σ v)
  source σ Z T v = Q.apply₂ σ (Shape.prefix a b z t (At.K1 z t) Z T) v
    ∙ cong (λ f → Shape.apply₂ a b z t f (R.replace σ v)) (Q.prefix σ (At.K1 z t) Z T)
  target : ∀ {m n} (σ : Fin m → N.Term n) (Z T v : N.Term m)
    → R.replace σ (Equations.target a b z t Z T v) ≡ Equations.target a b z t (R.replace σ Z) (R.replace σ T) (R.replace σ v)
  target σ Z T v = Q.normal σ T v

module Laws (a b z t : Nat) (Z T : N.Term zero) where
  private
    σ : Fin 2 → N.Term zero
    σ i = R.caseFin i T (λ j → R.caseFin j Z (λ ()))
    x y : N.Term 2
    x = R.var (fsuc fzero)
    y = R.var fzero
  c : N.Beta (Equations.c-source a b z t Z T) (Equations.c-target a b z t Z T)
  c = subst2 N.Beta (EquationNaturality.c-source a b z t σ x y)
    (EquationNaturality.c-target a b z t σ x y)
    (A.beta-replace σ (CD.beta-rounds 16 {T = Equations.c-source a b z t x y}
      {V = Equations.c-target a b z t x y} refl))
  f : N.Beta (Equations.f-source a b z t Z T) (Equations.f-target a b z t Z T)
  f = subst2 N.Beta (EquationNaturality.f-source a b z t σ x y)
    (EquationNaturality.f-target a b z t σ x y)
    (A.beta-replace σ (CD.beta-rounds 16 {T = Equations.f-source a b z t x y}
      {V = Equations.f-target a b z t x y} refl))
  hf : N.Beta (Equations.hf-source a b z t Z T) (Equations.hf-target a b z t Z T)
  hf = subst2 N.Beta (EquationNaturality.hf-source a b z t σ x y)
    (EquationNaturality.hf-target a b z t σ x y)
    (A.beta-replace σ (CD.beta-rounds 16 {T = Equations.hf-source a b z t x y}
      {V = Equations.hf-target a b z t x y} refl))
  hc : N.Beta (Equations.hc-source a b z t Z T) (Equations.hc-target a b z t Z T)
  hc = subst2 N.Beta (EquationNaturality.hc-source a b z t σ x y)
    (EquationNaturality.hc-target a b z t σ x y)
    (A.beta-replace σ (CD.beta-rounds 16 {T = Equations.hc-source a b z t x y}
      {V = Equations.hc-target a b z t x y} refl))
  hg : N.Beta (Equations.hg-source a b z t Z T) (Equations.hg-target a b z t Z T)
  hg = subst2 N.Beta (EquationNaturality.hg-source a b z t σ x y)
    (EquationNaturality.hg-target a b z t σ x y)
    (A.beta-replace σ (CD.beta-rounds 16 {T = Equations.hg-source a b z t x y}
      {V = Equations.hg-target a b z t x y} refl))
  g : N.Beta (Equations.g-source a b z t Z T) (Equations.g-target a b z t Z T)
  g = subst2 N.Beta (EquationNaturality.g-source a b z t σ x y)
    (EquationNaturality.g-target a b z t σ x y)
    (A.beta-replace σ (CD.beta-rounds 16 {T = Equations.g-source a b z t x y}
      {V = Equations.g-target a b z t x y} refl))
  forward : (v : N.Term zero) → R.Steps (Equations.source a b z t Z T v) (Equations.target a b z t Z T v)
  forward v = subst2 R.Steps (EquationNaturality.source a b z t τ xx yy vv)
    (EquationNaturality.target a b z t τ xx yy vv)
    (Action.steps τ (R.rounds-sound 16 (Equations.source a b z t xx yy vv)))
    where
    τ : Fin 3 → N.Term zero
    τ i = R.caseFin i v (λ j → R.caseFin j T (λ k → R.caseFin k Z (λ ())))
    xx yy vv : N.Term 3
    xx = R.var (fsuc (fsuc fzero))
    yy = R.var (fsuc fzero)
    vv = R.var fzero
