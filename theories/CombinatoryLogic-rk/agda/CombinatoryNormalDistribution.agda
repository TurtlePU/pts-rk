{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalDistribution where

-- The dependent S scheme is constructed through the same total normal
-- constructors as all other terms. Fresh-variable application builds its
-- dependent families; no arbitrary quotation or native evaluator is used.
open import PTSPrelude
import CombinatoryNormalAlgebra as N
import CombinatoryNormalRenaming as R
import CombinatoryNormalFunctionOperations as F
import CombinatoryNormalWeakening as W
import CombinatoryNormalCatalogue as Catalogue
import CombinatoryCanonicalAtoms as Atoms
import NativeTyping as Native
import CatalogueStages as St
import CatalogueBasis as Basis
import CombinatoryNormalTelescopes as T
import CombinatoryNormalTemplates as TP
import BoundedReduction as Raw
import NativeInversion as Inversion
import CombinatoryNormalDistributionFamily as FamilyImpl
import CombinatoryNormalValues as V

module Distribution (a b c : Nat) where
  private module First = Catalogue.Product a b
  U = First.U
  A = First.A
  Btype = First.F
  A₂ = First.A₂
  Bx = First.Bx
  wf₀ = Native.wf-empty
  wf₁ = N.extension-wellformed wf₀ U
  wf₂ = N.extension-wellformed wf₁ Btype
  module Family = FamilyImpl.Family wf₂ A₂ Bx c
  template : TP.Template Native.empty Atoms.empty (St.domain-ranks (Basis.S a b c)) c
  template = TP.bind U (TP.bind Btype Family.template)
  telescope = TP.Template.telescope template
  value : V.Value Native.empty Atoms.empty
  value = TP.value template
  term = TP.Template.term template
