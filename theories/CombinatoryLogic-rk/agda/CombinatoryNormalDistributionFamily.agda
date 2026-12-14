{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalDistributionFamily where

-- The dependent S scheme is constructed through the same total normal
-- constructors as all other terms. Fresh-variable application builds its
-- dependent families; no arbitrary quotation or native evaluator is used.
open import PTSPrelude
import CombinatoryNormalAlgebra as N
import CombinatoryNormalRenaming as R
import CombinatoryNormalFunctionOperations as F
import CombinatoryNormalWeakening as W
import CombinatoryAnnotatedBracket as Context
import NativeTyping as Native
import CatalogueStages as St
import CombinatoryNormalTelescopes as T
import CombinatoryNormalTemplates as TP
import BoundedReduction as Raw
import NativeInversion as Inversion
import CombinatoryNormalDistributionTail as TailImpl
import CombinatoryNormalValues as V

module Family {n a b : Nat} {Γ : Native.Context n} {Δ : Context.Context n}
  (wf₂ : Native.WellFormed Γ) (A₂ : N.Type Γ Δ a)
  (Bx : N.Type (N.native-extension A₂) (N.code-extension A₂) b) (c : Nat) where
  Cbody = N.product Bx (N.universe c)
  private module Fresh = W.Fresh A₂ Cbody
  Ctype = Fresh.type
  wf₃ = N.extension-wellformed wf₂ Ctype
  ρC = R.weakening Ctype
  A₃ = Fresh.domain
  ρCx = Fresh.lifted
  BxF = R.Along.type ρCx Bx
  CbodyF = Fresh.family
  private module Opened = R.OpenFunction wf₃ Fresh.domain Fresh.family Fresh.term
  Cx : N.Term Fresh.family
  Cx = Opened.term
  Cx′ = N.convert {A = CbodyF} (N.product BxF (N.universe c))
    (Inversion.beta-path (R.product-read ρCx Bx (N.universe c)
      ∙ cong (Raw.pi (N.read-type BxF)) (R.Along.read-type (R.Along.lift ρCx Bx) (N.universe c)))) Cx
  module Tail = TailImpl.Tail wf₃ A₃ BxF c Cx′
  template : TP.Template Γ Δ
    (max (suc a) (suc b) St.∷ max (suc a) (max (suc b) c) St.∷ max (suc a) b St.∷ a St.∷ St.[]) c
  template = TP.bind Ctype Tail.template
  telescope = TP.Template.telescope template
  value : V.Value Γ Δ
  value = TP.value template
