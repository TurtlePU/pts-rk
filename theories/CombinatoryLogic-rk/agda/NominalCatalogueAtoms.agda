{-# OPTIONS --cubical --safe --guardedness #-}
module NominalCatalogueAtoms where
open import PTSPrelude
open import NominalModel using (Model)
import NominalStructure
import NominalCatalogueTypes as Types
import NominalOperations as N
import NativeCatalogueAtoms as Raw
import CatalogueBasis as Basis

record Atoms (m : Model) : Set where
  open NominalStructure.Structure m
  open Types.Types m
  field
    I1 : {Γ : Con} (a : Nat) → Tm Γ
    I6 I7 : {Γ : Con} (a b : Nat) → Tm Γ
    P3 : {Γ : Con} (a b c : Nat) → Tm Γ
    I1-type : {Γ : Con} (a : Nat) → tyOf (I1 {Γ} a) ≡ (Basis.rank (Basis.I1 a) , I1Type a)
    I6-type : {Γ : Con} (a b : Nat) → tyOf (I6 {Γ} a b) ≡ (1 , I6Type a)
    I7-type : {Γ : Con} (a b : Nat) → tyOf (I7 {Γ} a b) ≡ (suc a , I7Type a)
    P3-type : {Γ : Con} (a b c : Nat) → tyOf (P3 {Γ} a b c) ≡ (1 , P3Type a)
    I1-code : {Γ : Con} (a : Nat) → NominalStructure.body (I1 {Γ} a) ≡ Raw.I1 a
    I6-code : {Γ : Con} (a b : Nat) → NominalStructure.body (I6 {Γ} a b) ≡ Raw.I6 a b
    I7-code : {Γ : Con} (a b : Nat) → NominalStructure.body (I7 {Γ} a b) ≡ Raw.I7 a b
    P3-code : {Γ : Con} (a b c : Nat) → NominalStructure.body (P3 {Γ} a b c) ≡ Raw.P3 a b c

module Change (m : Model) where
  open NominalStructure.Structure m
  abstract
    type-along : {Γ : Con} {r : Nat} {t : Tm Γ} {A B : Ty Γ r}
      → tyOf t ≡ (r , A) → B ≡ A → tyOf t ≡ (r , B)
    type-along {r = r} p e = p ∙ cong (λ T → r , T) (sym e)
