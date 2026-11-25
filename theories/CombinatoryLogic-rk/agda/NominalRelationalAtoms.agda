{-# OPTIONS --cubical --safe --guardedness #-}
module NominalRelationalAtoms where

-- Literal relational classifiers for retained fixed atoms. All clauses
-- use ordinary target operations only; membership uses explicit witnesses.
open import PTSPrelude
open import Agda.Primitive using (lzero)
open import Cubical.Foundations.HLevels using (hProp)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
import NominalModel as Interface
import NominalTotalDecoder as Decoder
import NominalContextAtomRecipes as AtomRecipes
import NominalContextKPRecipes as KPRecipes
import NominalContextKDirect as KDirect
import NativeCombinators as Raw
import NominalCatalogueTypes as Catalogue
import CatalogueBasis as Basis
import DisplayedImages as Image
import FunctionalDependentImage as Dependent

module Table (model : Interface.Model) (decoder : Decoder.TotalDecoder model) where
  private
    module M = Interface.Model model
    module D = Decoder.TotalDecoder decoder
    module Recipes = AtomRecipes.Recipes model decoder
    module Types = Catalogue.Types model
    module KPR = KPRecipes.Recipes model decoder
    module KD = KDirect.Recipes model decoder

  fresh : ∀ {γ a} (T : M.Ty γ a) → M.Tm (M.ext γ T)
  fresh {γ} {a} T = M.sndS {M.ext γ T} {γ} {a} {T}
    (subst (M.Sub (M.ext γ T)) (sym refl) (M.id {M.ext γ T}))

  decoded : ∀ {γ} (a : Nat) (T : M.Ty γ zero) → M.Ty (M.ext γ T) a
  decoded a T = D.decode a (fresh T)

  I1 : (γ : M.Con) (a : Nat) → M.Ty γ (Basis.rank (Basis.I1 a)) → hProp lzero
  I1 γ a = Dependent.Graph.relation (M.Pi {γ})
    (Image.Singleton M.ty-isSet (M.universe {γ} a))
    (λ T p W → fst (Dependent.Graph.relation (M.Pi {M.ext γ T})
      (Image.Singleton M.ty-isSet (decoded a T))
      (λ X q Z → fst (Image.Image (Image.Singleton M.ty-isSet (decoded a T))
        (λ V → M.subTy V (Recipes.weak X)) Z)) W))

  I6 : (γ : M.Con) (a : Nat) → M.Ty γ 1 → hProp lzero
  I6 γ a = Dependent.Graph.relation (M.Pi {γ})
    (Image.Singleton M.ty-isSet (M.universe {γ} a))
    (λ T p W → fst (Image.Singleton M.ty-isSet (M.universe {M.ext γ T} (suc a)) W))

  I7 : (γ : M.Con) (a : Nat) → M.Ty γ (suc a) → hProp lzero
  I7 γ a = Dependent.Graph.relation (M.Pi {γ})
    (Image.Singleton M.ty-isSet (M.universe {γ} a))
    (λ T p W → fst (Dependent.Graph.relation (M.Pi {M.ext γ T})
      (Image.Singleton M.ty-isSet (decoded a T))
      (λ X q Z → fst (Image.Singleton M.ty-isSet (M.universe {M.ext (M.ext γ T) X} zero) Z)) W))

  P3 : (γ : M.Con) (a : Nat) → M.Ty γ 1 → hProp lzero
  P3 γ a = Dependent.Graph.relation (M.Pi {γ})
    (Image.Singleton M.ty-isSet (M.universe {γ} a))
    (λ T p W → fst (Image.Singleton M.ty-isSet (M.universe {M.ext γ T} (suc (suc a))) W))

  I1-member : (γ : M.Con) (a : Nat) → fst (I1 γ a (Recipes.I1Type {γ} a))
  I1-member γ a = ∣ M.universe a , refl ,
    M.Pi (Recipes.varEl a) (M.subTy (Recipes.varEl a) (Recipes.weak (Recipes.varEl a))) ,
    ∣ Recipes.varEl a , refl , M.subTy (Recipes.varEl a) (Recipes.weak (Recipes.varEl a)) ,
      ∣ Recipes.varEl a , refl , refl ∣₁ , refl ∣₁ , refl ∣₁

  I6-member : (γ : M.Con) (a : Nat) → fst (I6 γ a (Types.I6Type {γ} a))
  I6-member γ a = ∣ M.universe a , refl , M.universe (suc a) , refl , refl ∣₁

  I7-member : (γ : M.Con) (a : Nat) → fst (I7 γ a (Recipes.I7Type {γ} a))
  I7-member γ a = ∣ M.universe a , refl , M.Pi (Recipes.varEl a) (M.universe zero) ,
    ∣ Recipes.varEl a , refl , M.universe zero , refl , refl ∣₁ , refl ∣₁

  P3-member : (γ : M.Con) (a : Nat) → fst (P3 γ a (Types.P3Type {γ} a))
  P3-member γ a = ∣ M.universe a , refl , M.universe (suc (suc a)) , refl , refl ∣₁

  P : (γ : M.Con) (a b : Nat) → M.Ty γ (suc (suc a)) → hProp lzero
  P γ a b = Dependent.Graph.relation (M.Pi {γ})
    (Image.Singleton M.ty-isSet (M.universe {γ} a))
    (λ T p W → fst (Dependent.Graph.relation (M.Pi {M.ext γ T})
      (Dependent.Graph.relation (M.Pi {M.ext γ T})
        (Image.Singleton M.ty-isSet (decoded a T))
        (λ X q Z → fst (Image.Singleton M.ty-isSet
          (M.universe {M.ext (M.ext γ T) X} b) Z)))
      (λ X q Z → fst (Image.Singleton M.ty-isSet
        (M.universe {M.ext (M.ext γ T) X} (max (suc a) b)) Z)) W))

  P-member : (γ : M.Con) (a b : Nat) → fst (P γ a b (KPR.PType {γ} a b))
  P-member γ a b = ∣ M.universe a , refl ,
    M.Pi (M.Pi (Recipes.varEl a) (M.universe b)) (M.universe (max (suc a) b)) ,
    ∣ M.Pi (Recipes.varEl a) (M.universe b) ,
      ∣ Recipes.varEl a , refl , M.universe b , refl , refl ∣₁ ,
      M.universe (max (suc a) b) , refl , refl ∣₁ , refl ∣₁

  module KParts {γ : M.Con} (a b : Nat)
    (T : M.Ty γ zero) (U : M.Ty (M.ext γ T) zero) where
    γAB = M.ext (M.ext γ T) U
    domain : M.Ty γAB a → hProp lzero
    domain = Image.Image (Image.Singleton M.ty-isSet (decoded a T))
      (λ V → M.subTy V (Recipes.weak U))
    second : (X : M.Ty γAB a) → M.Ty (M.ext γAB X) b → hProp lzero
    second X = Image.Image (Image.Singleton M.ty-isSet (decoded b U))
      (λ V → M.subTy V (Recipes.weak X))
    result : (X : M.Ty γAB a) (Y : M.Ty (M.ext γAB X) b)
      → M.Ty (M.ext (M.ext γAB X) Y) a → hProp lzero
    result X Y = Image.Image
      (Image.Image domain (λ V → M.subTy V (Recipes.weak X)))
      (λ V → M.subTy V (Recipes.weak Y))
    body : M.Ty γAB (max (suc a) (max (suc b) a)) → hProp lzero
    body = Dependent.Graph.relation (M.Pi {γAB}) domain
      (λ X p Z → fst (Dependent.Graph.relation (M.Pi {M.ext γAB X})
        (second X) (λ Y q W → fst (result X Y W)) Z))

  K : (γ : M.Con) (a b : Nat) → M.Ty γ (Raw.kRank a b) → hProp lzero
  K γ a b = Dependent.Graph.relation (M.Pi {γ})
    (Image.Singleton M.ty-isSet (M.universe {γ} a))
    (λ T p W → fst (Dependent.Graph.relation (M.Pi {M.ext γ T})
      (Image.Singleton M.ty-isSet (M.universe {M.ext γ T} b))
      (λ U q Z → fst (KParts.body a b T U Z)) W))

  K-member : (γ : M.Con) (a b : Nat) → fst (K γ a b (KD.KType {γ} a b))
  K-member γ a b = ∣ M.universe a , refl ,
    M.Pi (M.universe b) (M.Pi K.D (M.Pi K.E K.result)) ,
    ∣ M.universe b , refl , M.Pi K.D (M.Pi K.E K.result) ,
      ∣ K.D , ∣ Recipes.varEl a , refl , refl ∣₁ , M.Pi K.E K.result ,
        ∣ K.E , ∣ Recipes.varEl b , refl , refl ∣₁ , K.result ,
          ∣ M.subTy K.D K.wd , ∣ K.D , ∣ Recipes.varEl a , refl , refl ∣₁ , refl ∣₁ , refl ∣₁ ,
          refl ∣₁ , refl ∣₁ , refl ∣₁ , refl ∣₁
    where module K = KD.Type γ a b
