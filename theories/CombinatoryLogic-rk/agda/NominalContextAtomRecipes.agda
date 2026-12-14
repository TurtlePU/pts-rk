{-# OPTIONS --cubical --safe --guardedness #-}
module NominalContextAtomRecipes where
open import PTSPrelude
open import Cubical.Foundations.Prelude using (substRefl)
import NominalModel as Interface
import NominalTotalDecoder as Decoder
import NominalCatalogueTypes as Types
import NominalStructure
import CatalogueBasis as Basis

module Recipes (model : Interface.Model) (decoder : Decoder.TotalDecoder model) where
  module M = Interface.Model model
  module D = Decoder.TotalDecoder decoder
  module N = NominalStructure.Structure model
  module T = Types.Types model

  weak : {Γ : M.Con} {r : Nat} (A : M.Ty Γ r) → M.Sub (M.ext Γ A) Γ
  weak {Γ} {r} A = M.fstS {M.ext Γ A} {Γ} {r} {A}
    (subst (M.Sub (M.ext Γ A)) (sym refl) (M.id {M.ext Γ A}))

  varEl : {Γ : M.Con} (a : Nat) → M.Ty (M.ext Γ (M.universe {Γ} a)) a
  varEl {Γ} a = D.decode {M.ext Γ (M.universe {Γ} a)} a
    (M.sndS {M.ext Γ (M.universe {Γ} a)} {Γ} {zero} {M.universe {Γ} a}
      (subst (M.Sub (M.ext Γ (M.universe {Γ} a))) (sym refl)
        (M.id {M.ext Γ (M.universe {Γ} a)})))

  I1Type : {Γ : M.Con} (a : Nat) → M.Ty Γ (Basis.rank (Basis.I1 a))
  I1Type {Γ} a = M.Pi {Γ} (M.universe {Γ} a)
    (M.Pi {M.ext Γ (M.universe {Γ} a)} (varEl {Γ} a)
      (M.subTy (varEl {Γ} a) (weak (varEl {Γ} a))))
  I7Type : {Γ : M.Con} (a : Nat) → M.Ty Γ (suc a)
  I7Type {Γ} a = M.Pi {Γ} (M.universe {Γ} a)
    (M.Pi {M.ext Γ (M.universe {Γ} a)} (varEl {Γ} a) (M.universe zero))

  abstract
    weak-agrees : {Γ : M.Con} {r : Nat} (A : M.Ty Γ r) → weak A ≡ N.wk A
    weak-agrees {Γ} {r} A = cong (M.fstS {M.ext Γ A} {Γ} {r} {A})
      (substRefl {B = M.Sub (M.ext Γ A)} (M.id {M.ext Γ A}))
    varEl-agrees : {Γ : M.Con} (a : Nat) → varEl {Γ} a ≡ N.varEl {Γ} a
    varEl-agrees {Γ} a = cong
      (λ σ → D.decode {M.ext Γ (M.universe {Γ} a)} a
        (M.sndS {M.ext Γ (M.universe {Γ} a)} {Γ} {zero} {M.universe {Γ} a} σ))
      (substRefl {B = M.Sub (M.ext Γ (M.universe {Γ} a))}
        (M.id {M.ext Γ (M.universe {Γ} a)}))
      ∙ D.agrees a (N.q (M.universe {Γ} a)) (N.varUType {Γ} a)

    I1-agrees : {Γ : M.Con} (a : Nat) → I1Type {Γ} a ≡ T.I1Type {Γ} a
    I1-agrees {Γ} a = cong (M.Pi {Γ} (M.universe {Γ} a))
      (cong (λ σ → M.Pi (varEl {Γ} a) (M.subTy (varEl {Γ} a) σ))
        (weak-agrees (varEl {Γ} a))
        ∙ (λ i → M.Pi (varEl-agrees {Γ} a i)
          (M.subTy (varEl-agrees {Γ} a i) (N.wk (varEl-agrees {Γ} a i)))))
    I7-agrees : {Γ : M.Con} (a : Nat) → I7Type {Γ} a ≡ T.I7Type {Γ} a
    I7-agrees {Γ} a = cong (M.Pi {Γ} (M.universe {Γ} a))
      (λ i → M.Pi (varEl-agrees {Γ} a i) (M.universe zero))
