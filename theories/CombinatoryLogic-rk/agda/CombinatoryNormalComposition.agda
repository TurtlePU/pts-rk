{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalComposition where

-- Dependent composition over arbitrary canonical input families. This is an
-- actual constructor, not a normalization-success or typing-result premise.
open import PTSPrelude
import CombinatoryAnnotatedBracket as C
import CombinatoryNormalAlgebra as N
import CombinatoryNormalRenaming as R
import CombinatoryNormalFunctionOperations as F
import NativeTyping as Native
import CatalogueStages as St
import CombinatoryNormalTelescopes as T
import CombinatoryNormalTemplates as TP
import NativeInversion as Inversion

module Compose {n a b c : Nat} {Γ : Native.Context n} {Δ : C.Context n}
  (wf : Native.WellFormed Γ) (A : N.Type Γ Δ a)
  (B : N.Type (N.native-extension A) (N.code-extension A) b)
  (C : N.Type (N.native-extension B) (N.code-extension B) c)
  (f : N.Term (N.product A (N.product B C))) where
  G = N.product A B
  ρ = R.weakening G
  A′ = R.Along.type ρ A
  ρx = R.Along.lift ρ A
  B′ = R.Along.type ρx B
  C′ = R.Along.type (R.Along.lift ρx B) C
  F′ = R.Along.type ρx (N.product B C)
  f′ = F.Rename.term ρ A (N.product B C) f
  g′ = F.Fresh.term A B
  wfG = N.extension-wellformed wf G
  fx = R.OpenFunction.term wfG A′ F′ f′
  gx = R.OpenFunction.term wfG A′ B′ g′
  fx′ = N.convert (N.product B′ C′) (Inversion.beta-path (R.product-read ρx B C)) fx
  wfGx = N.extension-wellformed wfG A′
  result-type = N.instantiate wfGx B′ C′ gx
  body : N.Term result-type
  body = N.application wfGx B′ C′ fx′ gx
  rank = max (suc (max (suc a) b)) (max (suc a) c)
  template : TP.Template Γ Δ (max (suc a) b St.∷ a St.∷ St.[]) c
  template = TP.bind G (TP.bind A′ (TP.end body))
  telescope = TP.Template.telescope template
  type : N.Type Γ Δ rank
  type = T.fold telescope
  term : N.Term type
  term = TP.Template.term template
