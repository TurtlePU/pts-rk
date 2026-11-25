{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalDistributor where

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
import BoundedReduction as Raw
import CombinatoryNormalComposition as Composition
import CombinatoryNormalValues as V

module Distributor {n a b c : Nat} {Γ : Native.Context n} {Δ : C.Context n}
  (wf₃ : Native.WellFormed Γ) (A₃ : N.Type Γ Δ a)
  (BxF : N.Type (N.native-extension A₃) (N.code-extension A₃) b)
  (CxyType : N.Type (N.native-extension BxF) (N.code-extension BxF) c) where
  Fbody = N.product BxF CxyType
  Ftype = N.product A₃ Fbody
  ρf = R.weakening Ftype
  A₄ = R.Along.type ρf A₃
  ρfx = R.Along.lift ρf A₃
  BxG = R.Along.type ρfx BxF
  CxyF = R.Along.type (R.Along.lift ρfx BxF) CxyType
  f₄raw = F.Fresh.term A₃ Fbody
  f₄ = N.convert (N.product A₄ (N.product BxG CxyF))
    (Inversion.beta-path (cong (Raw.pi (N.read-type A₄)) (R.product-read ρfx BxF CxyType))) f₄raw
  wf₄ = N.extension-wellformed wf₃ Ftype
  module Composed = Composition.Compose wf₄ A₄ BxG CxyF f₄
  rank = max (suc (max (suc a) (max (suc b) c))) Composed.rank
  template : TP.Template Γ Δ
    (max (suc a) (max (suc b) c) St.∷ max (suc a) b St.∷ a St.∷ St.[]) c
  template = TP.bind Ftype Composed.template
  telescope = TP.Template.telescope template
  type : N.Type Γ Δ rank
  type = T.fold telescope
  term : N.Term type
  term = TP.Template.term template
  value : V.Value Γ Δ
  value = TP.value template
