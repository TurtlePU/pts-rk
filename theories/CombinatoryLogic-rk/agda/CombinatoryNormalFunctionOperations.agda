{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalFunctionOperations where

-- Generic product-view transports keep fixed large catalogue certificates
-- abstract during elaboration; executable fields still use pure renaming.
open import PTSPrelude
import CombinatoryAnnotatedBracket as C
import CombinatoryNormalAlgebra as N
import CombinatoryNormalRenaming as R
import NativeTyping as Native
import NativeInversion as Inversion

module Fresh {n a b : Nat} {Γ : Native.Context n} {Δ : C.Context n}
  (A : N.Type Γ Δ a) (B : N.Type (N.native-extension A) (N.code-extension A) b) where
  type = N.product A B
  ρ = R.weakening type
  domain = R.Along.type ρ A
  family = R.Along.type (R.Along.lift ρ A) B
  term : N.Term (N.product domain family)
  term = N.convert (N.product domain family) (Inversion.beta-path (N.weaken-type-read type type ∙ sym (R.Along.read-type ρ type) ∙ R.product-read ρ A B)) (N.newest type)

module Rename {m n a b : Nat} {Γ : Native.Context m} {Δ : C.Context m}
  {Γ′ : Native.Context n} {Δ′ : C.Context n} (ρ : R.Renaming Γ Δ Γ′ Δ′)
  (A : N.Type Γ Δ a) (B : N.Type (N.native-extension A) (N.code-extension A) b)
  (f : N.Term (N.product A B)) where
  domain = R.Along.type ρ A
  family = R.Along.type (R.Along.lift ρ A) B
  term : N.Term (N.product domain family)
  term = N.convert (N.product domain family) (Inversion.beta-path (R.product-read ρ A B)) (R.Along.term ρ f)

module Twice {k m n a b : Nat} {Γ : Native.Context k} {Δ : C.Context k}
  {Γ′ : Native.Context m} {Δ′ : C.Context m} {Γ″ : Native.Context n} {Δ″ : C.Context n}
  (ρ : R.Renaming Γ Δ Γ′ Δ′) (τ : R.Renaming Γ′ Δ′ Γ″ Δ″)
  (A : N.Type Γ Δ a) (B : N.Type (N.native-extension A) (N.code-extension A) b) where
  A′ = R.Along.type ρ A
  B′ = R.Along.type (R.Along.lift ρ A) B
  domain = R.Along.type τ A′
  family = R.Along.type (R.Along.lift τ A′) B′
  coerce : N.Term (R.Along.type τ (R.Along.type ρ (N.product A B))) → N.Term (N.product domain family)
  coerce = N.convert (N.product domain family) (Inversion.beta-path
    (R.read-path τ (R.Along.type ρ (N.product A B)) (N.product A′ B′) (R.product-read ρ A B)
      ∙ R.product-read τ A′ B′))

module FamilyProduct {n a : Nat} {Γ : Native.Context n} {Δ : C.Context n}
  (wf : Native.WellFormed Γ) (A : N.Type Γ Δ a) (b : Nat)
  (family : N.Term (N.product A (N.universe b))) where
  opened = R.OpenFunction.term wf A (N.universe b) family
  body = N.as-type b opened
  type : N.Type Γ Δ (max (suc a) b)
  type = N.product A body
