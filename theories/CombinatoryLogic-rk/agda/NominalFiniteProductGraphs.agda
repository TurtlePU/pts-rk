{-# OPTIONS --cubical --safe --guardedness #-}
module NominalFiniteProductGraphs where

open import PTSPrelude
open import Agda.Primitive using (lzero)
open import Cubical.Foundations.HLevels using (hProp)
import DisplayedImages as Image
import NominalModel as Interface
import FunctionalDependentImage as Dep
import FunctionalSingletonPath as Singleton

module Graphs (model : Interface.Model) where
  module M = Interface.Model model

  module Product {γ : M.Con} {a b : Nat}
    (R : M.Ty γ a → hProp lzero)
    (Q : (T : M.Ty γ a) → fst (R T) → M.Ty (M.ext γ T) b → Set)
    (unique : Image.Functional R) (chosen : Image.Total R)
    (section : (T : M.Ty γ a) (p : fst (R T)) → Σ (M.Ty (M.ext γ T) b) (Q T p))
    (fibre : (T : M.Ty γ a) (p : fst (R T)) (U V : M.Ty (M.ext γ T) b)
      → Q T p U → Q T p V → U ≡ V) where
    module G = Dep.Graph (M.Pi {γ} {a} {b}) R Q
    module Selected = G.Selected M.ty-isSet unique chosen section fibre
    open G using (relation; introduce) public
    open Selected using (result; total; functional; canonical; chosen-member) public
    module Path (x : M.Ty γ (max (suc a) b)) (e : x ≡ result) where
      open Singleton.Path M.ty-isSet relation functional total x e public
        renaming (relation to image-path; total to total-path; functional to functional-path)

  module Simple {γ : M.Con} {a b : Nat}
    (T : M.Ty γ a) (family : (V : M.Ty γ a) → M.Ty (M.ext γ V) b) where
    open Product (Image.Singleton M.ty-isSet T)
      (λ V p W → fst (Image.Singleton M.ty-isSet (family V) W))
      (λ V W p q → p ∙ sym q) (T , refl)
      (λ V p → family V , refl) (λ V p W Z q r → q ∙ sym r) public

  module Double {γ : M.Con} {a : Nat} (T : M.Ty γ a) (b c : Nat) where
    private module First = Simple T (λ V → M.universe {M.ext γ V} b)
    open Product First.relation
      (λ V p W → fst (Image.Singleton M.ty-isSet (M.universe {M.ext γ V} c) W))
      First.functional First.total
      (λ V p → M.universe {M.ext γ V} c , refl)
      (λ V p W Z q r → q ∙ sym r) public
