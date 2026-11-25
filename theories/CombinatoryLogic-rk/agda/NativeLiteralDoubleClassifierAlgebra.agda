{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDoubleClassifierAlgebra where

open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralDoubleKApply as K
import NativeLiteralDoubleVaryingAlgebra as V
import NativeLiteralCatalogue as At
import NativeLiteralProgramSubstitution as Action
import NativeTyping as N
import NativeAlgebra as A
import NativeLiteralConstantDomain as CD
import BoundedReduction as R

normal : ∀ {n} → Nat → Nat → N.Term n → N.Term n → N.Term n
normal a b Z T = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
  (R.pi (V.at₂ T) (R.shift (V.at₂ Z))))
normal-replace : ∀ {m n} (σ : Fin m → N.Term n) a b (Z T : N.Term m)
  → R.replace σ (normal a b Z T) ≡ normal a b (R.replace σ Z) (R.replace σ T)
normal-replace σ a b Z T = cong (R.lam (R.U a)) (cong (R.lam (R.pi (R.var fzero) (R.U b)))
  (cong₂ R.pi (V.Natural.at₂-replace a b zero zero σ T)
    (A.replace-shift (R.liftSubstitution (R.liftSubstitution σ)) (V.at₂ Z)
      ∙ cong R.shift (V.Natural.at₂-replace a b zero zero σ Z))))

module Equations {n : Nat} (a b z t : Nat) (Z T : N.Term n) where
  private module S = V.Shape {n} a b z t
  r = max (suc t) z
  C = S.prefix (At.K18 z t r) Z T
  c-source = S.classify₂ (K.map₂ a b (At.subject (At.K17 z t zero)) Z) T
  c-target = S.c-type Z zero
  f-source = S.classify₂ (K.map₂ a b (At.subject (At.K17 z t r)) Z) T
  f-target = S.f-type Z C
  hf-source = K.fold₂ a b (S.prefix (At.K17 z t r) Z T)
  hf-target = S.hf Z C
  hc-source = K.fold₂ a b (S.prefix (At.K17 z t zero) Z T)
  hc-target = S.hc Z zero
  source : N.Term n → N.Term n
  source v = S.apply₂ (S.prefix (At.K5 z t) Z T) v
  target : N.Term n
  target = normal a b Z T

module Natural (a b z t : Nat) where
  private module Q = V.Natural a b z t
  private module E = V.EquationNaturality a b z t
  c-source : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.c-source a b z t Z T) ≡ Equations.c-source a b z t (R.replace σ Z) (R.replace σ T)
  c-source σ Z T = E.classify-head σ (At.K17 z t zero) Z T
  c-target : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.c-target a b z t Z T) ≡ Equations.c-target a b z t (R.replace σ Z) (R.replace σ T)
  c-target σ Z T = Q.c-type σ Z zero
  f-source : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.f-source a b z t Z T) ≡ Equations.f-source a b z t (R.replace σ Z) (R.replace σ T)
  f-source σ Z T = E.classify-head σ (At.K17 z t (max (suc t) z)) Z T
  f-target : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.f-target a b z t Z T) ≡ Equations.f-target a b z t (R.replace σ Z) (R.replace σ T)
  f-target σ Z T = Q.f-type σ Z (Equations.C a b z t Z T)
    ∙ cong (V.Shape.f-type a b z t (R.replace σ Z)) (Q.prefix σ (At.K18 z t (max (suc t) z)) Z T)
  hf-source : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.hf-source a b z t Z T) ≡ Equations.hf-source a b z t (R.replace σ Z) (R.replace σ T)
  hf-source σ Z T = E.fold-prefix σ (At.K17 z t (max (suc t) z)) Z T
  hf-target : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.hf-target a b z t Z T) ≡ Equations.hf-target a b z t (R.replace σ Z) (R.replace σ T)
  hf-target σ Z T = Q.hf σ Z (Equations.C a b z t Z T)
    ∙ cong (V.Shape.hf a b z t (R.replace σ Z)) (Q.prefix σ (At.K18 z t (max (suc t) z)) Z T)
  hc-source : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.hc-source a b z t Z T) ≡ Equations.hc-source a b z t (R.replace σ Z) (R.replace σ T)
  hc-source σ Z T = E.fold-prefix σ (At.K17 z t zero) Z T
  hc-target : ∀ {m n} (σ : Fin m → N.Term n) (Z T : N.Term m)
    → R.replace σ (Equations.hc-target a b z t Z T) ≡ Equations.hc-target a b z t (R.replace σ Z) (R.replace σ T)
  hc-target σ Z T = Q.hc σ Z zero
  source : ∀ {m n} (σ : Fin m → N.Term n) (Z T v : N.Term m)
    → R.replace σ (Equations.source a b z t Z T v) ≡ Equations.source a b z t (R.replace σ Z) (R.replace σ T) (R.replace σ v)
  source σ Z T v = Q.apply₂ σ (V.Shape.prefix a b z t (At.K5 z t) Z T) v
    ∙ cong (λ f → V.Shape.apply₂ a b z t f (R.replace σ v)) (Q.prefix σ (At.K5 z t) Z T)

module Laws (a b z t : Nat) (Z T : N.Term zero) where
  private
    σ : Fin 2 → N.Term zero
    σ i = R.caseFin i T (λ j → R.caseFin j Z (λ ()))
    x y : N.Term 2
    x = R.var (fsuc fzero)
    y = R.var fzero
  c : N.Beta (Equations.c-source a b z t Z T) (Equations.c-target a b z t Z T)
  c = subst2 N.Beta (Natural.c-source a b z t σ x y)
    (Natural.c-target a b z t σ x y)
    (A.beta-replace σ (CD.beta-rounds 16 {T = Equations.c-source a b z t x y}
      {V = Equations.c-target a b z t x y} refl))
  f : N.Beta (Equations.f-source a b z t Z T) (Equations.f-target a b z t Z T)
  f = subst2 N.Beta (Natural.f-source a b z t σ x y)
    (Natural.f-target a b z t σ x y)
    (A.beta-replace σ (CD.beta-rounds 16 {T = Equations.f-source a b z t x y}
      {V = Equations.f-target a b z t x y} refl))
  hf : N.Beta (Equations.hf-source a b z t Z T) (Equations.hf-target a b z t Z T)
  hf = subst2 N.Beta (Natural.hf-source a b z t σ x y)
    (Natural.hf-target a b z t σ x y)
    (A.beta-replace σ (CD.beta-rounds 16 {T = Equations.hf-source a b z t x y}
      {V = Equations.hf-target a b z t x y} refl))
  hc : N.Beta (Equations.hc-source a b z t Z T) (Equations.hc-target a b z t Z T)
  hc = subst2 N.Beta (Natural.hc-source a b z t σ x y)
    (Natural.hc-target a b z t σ x y)
    (A.beta-replace σ (CD.beta-rounds 16 {T = Equations.hc-source a b z t x y}
      {V = Equations.hc-target a b z t x y} refl))
  forward : (v : N.Term zero) → R.Steps (Equations.source a b z t Z T v) (normal a b Z T)
  forward v = subst2 R.Steps (Natural.source a b z t τ xx yy vv)
    (normal-replace τ a b xx yy)
    (Action.steps τ (R.rounds-sound 16 (Equations.source a b z t xx yy vv)))
    where
    τ : Fin 3 → N.Term zero
    τ i = R.caseFin i v (λ j → R.caseFin j T (λ k → R.caseFin k Z (λ ())))
    xx yy vv : N.Term 3
    xx = R.var (fsuc (fsuc fzero))
    yy = R.var (fsuc fzero)
    vv = R.var fzero
