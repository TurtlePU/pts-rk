{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatorySHeadTargets where

-- A redundant literal head does not change the fixed S equation. The whole
-- endpoint package is contractible; no native soundness premise is needed.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (isContr)
import StrongCombinatory as C
import CombinatoryFiniteBetaTargets as Old

head-exact : ∀ {Γ} {head head′ : C.Tm Γ}
  → C.Catalogue.TermExact head head′ → head′ ≡ head
head-exact C.Catalogue.term-exact = refl

head-canonical : ∀ {Γ} (head : C.Tm Γ)
  (p : Σ (C.Tm Γ) (C.Catalogue.TermExact head))
  → p ≡ (head , C.Catalogue.term-exact)
head-canonical head (head′ , C.Catalogue.term-exact) = refl

module Endpoints {Γ : C.Con} {head : C.Tm Γ}
  (a b c : Nat) (guards : C.Template.Guards a b c)
  (sp : C.Spine head 3) (f g x : C.Tm Γ)
  (df : C.Ap (C.run sp) f) (dg : C.Ap (C.runAp df) g)
  (dx : C.Ap (C.runAp dg) x) (fx : C.Ap f x) (gx : C.Ap g x)
  (fxgx : C.Ap (C.runAp fx) (C.runAp gx)) (p : C.apTy dx ≡ C.apTy fxgx) where
  Package : Set
  Package = Σ (C.Tm Γ) (λ u → Σ (C.Tm Γ)
    (C.STarget a b c guards sp f g x df dg dx fx gx fxgx p u))
  center : Package
  center = C.runAp dx , C.runAp fxgx , C.s-beta-target
  canonical : (q : Package) → q ≡ center
  canonical (u , v , C.s-beta-target-with head′ C.Catalogue.term-exact) = refl
  contractible : isContr Package
  contractible = center , λ q → sym (canonical q)

module Equation {Γ : C.Con} (a b c : Nat) (guards : C.Template.Guards a b c)
  (sp : C.Spine (C.subTm (C.S-guarded a b c guards) (C.eps {Γ = Γ})) 3)
  (f g x : C.Tm Γ) (df : C.Ap (C.run sp) f) (dg : C.Ap (C.runAp df) g)
  (dx : C.Ap (C.runAp dg) x) (fx : C.Ap f x) (gx : C.Ap g x)
  (fxgx : C.Ap (C.runAp fx) (C.runAp gx)) (p : C.apTy dx ≡ C.apTy fxgx) where
  private module Original = Old.S a b c guards sp f g x df dg dx fx gx fxgx p
  exact = Original.exact
  derived = Original.derived
  agrees = Original.agrees

  canonical-path : C.beta-S-guarded a b c guards sp f g x df dg dx fx gx fxgx p
    (C.runAp dx) (C.runAp fxgx) C.s-beta-target p
    ≡ C.beta-S a b c guards sp f g x df dg dx fx gx fxgx p
  canonical-path = refl
