{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalDistributionTail where

open import PTSPrelude
open import FiniteSyntax using (fzero)
import CombinatoryAnnotatedBracket as C
import CombinatoryNormalAlgebra as N
import CombinatoryNormalRenaming as R
import CombinatoryNormalFunctionOperations as F
import NativeTyping as Native
import NativeInversion as Inversion
import CombinatoryNormalDistributor as Distributor
import CombinatoryNormalValues as V
import CombinatoryNormalTemplates as TP
import BoundedReduction as Raw

module Tail {n a b : Nat} {Γ : Native.Context n} {Δ : C.Context n}
  (wf₃ : Native.WellFormed Γ) (A₃ : N.Type Γ Δ a)
  (BxF : N.Type (N.native-extension A₃) (N.code-extension A₃) b) (c : Nat)
  (Cx′ : N.Term (N.product BxF (N.universe c))) where
  wfFx = N.extension-wellformed wf₃ A₃
  Cxy : N.Term (N.universe {Γ = N.native-extension BxF} {N.code-extension BxF} c)
  Cxy = F.FamilyProduct.opened wfFx BxF c Cx′
  CxyType : N.Type (N.native-extension BxF) (N.code-extension BxF) c
  CxyType = F.FamilyProduct.body wfFx BxF c Cx′
  module Built = Distributor.Distributor wf₃ A₃ BxF CxyType
  template = Built.template
  telescope = TP.Template.telescope template
  value : V.Value Γ Δ
  value = TP.value template
