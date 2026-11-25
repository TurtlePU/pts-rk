{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentsApplication where

-- Direct dependent application at an input-only, monotone output grade.
-- The grade is tabulated from finite raw inputs; execution still uses the
-- original hereditary algorithm, and never normalizes native expansions.
open import PTSPrelude
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import NativeRanks using (max-left; max-right; max-least)
import PTSNormal as P
import CombinatoryGeneratedNormal as G
import CumulativeRestriction as R
import PTSFragments as F
import PTSFragmentsTyped as Typed
import FragmentOperationBounds as Bound
open Bound public using () renaming
  (application-grade to AppGrade; application-monotone to AppGrade-monotone)
private variable gf gx hf hx : Nat

module Application {a b : Nat} (Γ : P.Con) (A : P.Ty Γ a) (B : P.Ty (P.ext Γ A) b) where
  apply : Typed.Fibre gf Γ (P.Pi A B) → (x : Typed.Fibre gx Γ A)
    → Typed.Fibre (AppGrade gf gx) Γ (P.instantiate A B (R.value x))
  apply {gf = gf} {gx = gx} f x = R.bounded (P.app A B (R.value f) (R.value x))
    (max-least (snd (snd (snd bounds)))
      (max-least (max-least (fst (snd (snd bounds))) (fst (snd bounds))) (fst bounds)))
    where
    bounds = Bound.graded-application gf gx (G.Con.telescope (snd Γ)) a b
      (G.Ty.code A) (G.Ty.code B) (G.Tm.code (R.value f)) (G.Tm.code (R.value x))
      (≤-trans (Typed.context-bound f) (max-left gf gx))
      (≤-trans (max-right _ _) (Typed.type-bound f))
      (Typed.term-bound f) (Typed.term-bound x)

  apply-data : (f : Typed.Fibre gf Γ (P.Pi A B)) (x : Typed.Fibre gx Γ A)
    → R.value (apply f x) ≡ P.app A B (R.value f) (R.value x)
  apply-data f x = refl

  apply-include : (pf : gf ≤ hf) (px : gx ≤ hx)
    (f : Typed.Fibre gf Γ (P.Pi A B)) (x : Typed.Fibre gx Γ A)
    → Typed.include (AppGrade-monotone pf px) (apply f x)
      ≡ apply (Typed.include pf f) (Typed.include px x)
  apply-include pf px f x = refl

  apply-value : (f : Typed.Fibre gf Γ (P.Pi A B)) (x : Typed.Fibre gx Γ A)
    → F.Tm (Typed.context (apply f x))
  apply-value f x = Typed.value (apply f x)

  classifier : (f : Typed.Fibre gf Γ (P.Pi A B)) (x : Typed.Fibre gx Γ A)
    → P.tyOf (F.readTm {Γ = Typed.context (apply f x)} (apply-value f x))
      ≡ (b , P.instantiate A B (R.value x))
  classifier f x = refl
