{-# OPTIONS --cubical --safe --guardedness #-}
module NominalRelationalProduct where

-- Product substitution for dependent relational graph fibres. All data and
-- laws are ordinary target-model inputs; no source interpretation is assumed.
open import PTSPrelude
open import Agda.Primitive using (lzero)
open import Cubical.Foundations.Prelude using (isProp→PathP)
open import Cubical.Foundations.HLevels using (hProp; isPropΠ4)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
import DisplayedImages as Image
import FunctionalDependentImage as Dependent
import FunctionalRelationPath as Equality
import NominalModel as Interface
import NominalContextualApplication as Existing
import NominalContextProduct as Product

module Path (model : Interface.Model) where
  module M = Interface.Model model
  module Base = Existing.ModelInterpret model
  module H = Base.Graph Base.standard

  module Fibres {γ δ : M.Con} {a b : Nat}
    (R : M.Ty δ a → hProp lzero)
    (chosen : Image.Total R) (unique : Image.Functional R)
    (Q : (D : M.Ty δ a) → fst (R D) → M.Ty (M.ext δ D) b → hProp lzero)
    (section : (D : M.Ty δ a) (p : fst (R D)) → Image.Total (Q D p))
    (unique-fibre : (D : M.Ty δ a) (p : fst (R D)) → Image.Functional (Q D p))
    (σ : M.Sub γ δ) where

    D = fst chosen
    hD = snd chosen
    E = fst (section D hD)
    hE = snd (section D hD)
    module Left = Dependent.Graph (M.Pi {δ} {a} {b}) R (λ V p W → fst (Q V p W))
    module LeftChosen = Left.Selected M.ty-isSet unique chosen section unique-fibre
    reindex : M.Ty δ (max (suc a) b) → M.Ty γ (max (suc a) b)
    reindex V = M.subTy V σ
    domain : M.Ty γ a → hProp lzero
    domain = Image.Image R (λ V → M.subTy V σ)
    domain-total : Image.Total domain
    domain-total = Image.image-total R (λ V → M.subTy V σ) chosen
    domain-unique : Image.Functional domain
    domain-unique = Base.image-functional M.ty-isSet R (λ V → M.subTy V σ) unique

    module Lift (T : M.Ty γ a) (p : fst (domain T)) where
      Ω = M.ext γ T
      id′ = subst (M.Sub Ω) (sym refl) (M.id {Ω})
      weak = M.fstS {Ω} {γ} {a} {T} id′
      fresh = M.sndS {Ω} {γ} {a} {T} id′
      module Actual = H.ProductLift {γ} {δ} {Ω} {a} D R hD unique σ weak fresh
        (H.action-variable-graph {Ω} {γ} {a} T domain p id′)
      arrow : M.Sub Ω (M.ext δ D)
      arrow = Actual.derived

    family : (T : M.Ty γ a) → fst (domain T) → M.Ty (M.ext γ T) b → hProp lzero
    family T p = Image.Image (Q D hD) (λ W → M.subTy W (Lift.arrow T p))
    family-total : (T : M.Ty γ a) (p : fst (domain T)) → Image.Total (family T p)
    family-total T p = Image.image-total (Q D hD) (λ W → M.subTy W (Lift.arrow T p)) (section D hD)
    family-unique : (T : M.Ty γ a) (p : fst (domain T)) → Image.Functional (family T p)
    family-unique T p = Base.image-functional M.ty-isSet (Q D hD)
      (λ W → M.subTy W (Lift.arrow T p)) (unique-fibre D hD)
    module Right = Dependent.Graph (M.Pi {γ} {a} {b}) domain (λ V p W → fst (family V p W))
    module RightChosen = Right.Selected M.ty-isSet domain-unique domain-total family-total family-unique
    module Old = Product.Product.Path model {γ} {δ} {a} {b} D R hD unique E σ

    left-total : Image.Total (Image.Image Left.relation reindex)
    left-total = Image.image-total Left.relation reindex LeftChosen.total
    left-unique : Image.Functional (Image.Image Left.relation reindex)
    left-unique = Base.image-functional M.ty-isSet Left.relation reindex LeftChosen.functional

    abstract
      value-path : M.subTy {γ} {δ} (M.Pi {δ} {a} {b} D E) σ ≡
        M.Pi {γ} {a} {b} (M.subTy {γ} {δ} D σ)
          (M.subTy E (Lift.arrow (M.subTy {γ} {δ} D σ) ∣ D , hD , refl ∣₁))
      value-path i = fst (Old.total-path i)

    private
      module Comparison = Equality.Between M.ty-isSet
        (Image.Image Left.relation reindex) Right.relation
        left-total RightChosen.total left-unique RightChosen.functional value-path
    open Comparison public
      renaming (relation to image-path; member to member-path; total to total-path; functional to functional-path)
      hiding (bundle)

    abstract
      bundle-path : Equality.package (Image.Image Left.relation reindex) left-total left-unique ≡
        Equality.package Right.relation RightChosen.total RightChosen.functional
      bundle-path = Comparison.bundle
