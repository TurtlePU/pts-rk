{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedCatalogueAtoms where

-- The retained I/P3 families as original native normal terms, in every
-- native context. Neither normalization nor a source typing theorem is input.
open import PTSPrelude
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
import NativeCatalogueAtoms as A
import NativeIdentityCatalogue as I
import CatalogueBasis as Basis
import NormalizedNaturalModel as M
import NormalizedFamilies as F
import NormalizedInference as N

I1Type : (Γ : M.Con) (a : Nat) → M.Ty Γ (Basis.rank (Basis.I1 a))
I1Type Γ a = F.normal-at (I.declared-type (I.I1 a)) (tt , tt , tt)
  ∣ A.I1-sorted (M.context Γ) a ∣₁
I6Type : (Γ : M.Con) (a : Nat) → M.Ty Γ 1
I6Type Γ a = F.normal-at (I.declared-type (I.I6 a zero)) (tt , tt)
  ∣ A.I6-sorted (M.context Γ) a zero ∣₁
I7Type : (Γ : M.Con) (a : Nat) → M.Ty Γ (suc a)
I7Type Γ a = F.normal-at (I.declared-type (I.I7 a zero)) (tt , tt , tt)
  ∣ A.I7-sorted (M.context Γ) a zero ∣₁
P3Type : (Γ : M.Con) (a : Nat) → M.Ty Γ 1
P3Type Γ a = F.normal-at (A.P3Type a) (tt , tt)
  ∣ A.P3-sorted (M.context Γ) a ∣₁

I1 : (Γ : M.Con) (a : Nat) → M.TmAt Γ (I1Type Γ a)
I1 Γ a = M.embedAt {Γ = Γ} (I1Type Γ a)
  (F.normal-at (A.I1 a) (tt , tt , tt) ∣ A.I1-typed (M.context Γ) a ∣₁)
I6 : (Γ : M.Con) (a b : Nat) → M.TmAt Γ (I6Type Γ a)
I6 Γ a b = M.embedAt {Γ = Γ} (I6Type Γ a)
  (F.normal-at (A.I6 a b) (tt , tt , tt) ∣ A.I6-typed (M.context Γ) a b ∣₁)
I7 : (Γ : M.Con) (a b : Nat) → M.TmAt Γ (I7Type Γ a)
I7 Γ a b = M.embedAt {Γ = Γ} (I7Type Γ a)
  (F.normal-at (A.I7 a b) (tt , tt , tt) ∣ A.I7-typed (M.context Γ) a b ∣₁)
P3 : (Γ : M.Con) (a b c : Nat) → M.TmAt Γ (P3Type Γ a)
P3 Γ a b c = M.embedAt {Γ = Γ} (P3Type Γ a)
  (F.normal-at (A.P3 a b c) (tt , (tt , tt) , tt) ∣ A.P3-typed (M.context Γ) a b c ∣₁)

I1-code : (Γ : M.Con) (a : Nat) → N.body (fst (I1 Γ a)) ≡ A.I1 a
I1-code Γ a = refl
I6-code : (Γ : M.Con) (a b : Nat) → N.body (fst (I6 Γ a b)) ≡ A.I6 a b
I6-code Γ a b = refl
I7-code : (Γ : M.Con) (a b : Nat) → N.body (fst (I7 Γ a b)) ≡ A.I7 a b
I7-code Γ a b = refl
P3-code : (Γ : M.Con) (a b c : Nat) → N.body (fst (P3 Γ a b c)) ≡ A.P3 a b c
P3-code Γ a b c = refl
