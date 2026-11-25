{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedCatalogueClassifiers where
open import PTSPrelude
import CatalogueBasis as B
import NativeCatalogueAtoms as Raw
import NormalizedModelAtoms as KPS
import NormalizedCatalogueAtoms as I
import NormalizedNaturalModel as M
import NormalizedFamilies as F
import NormalizedInference as T

type : (Γ : M.Con) (h : B.Atom) → M.Ty Γ (B.rank h)
type Γ (B.K a b) = KPS.KType Γ a b
type Γ (B.P a b) = KPS.PType Γ a b
type Γ (B.S a b c) = KPS.SType Γ a b c
type Γ (B.I1 a) = I.I1Type Γ a
type Γ (B.I6 a b) = I.I6Type Γ a
type Γ (B.I7 a b) = I.I7Type Γ a
type Γ (B.P3 a b c) = I.P3Type Γ a

type-code : (Γ : M.Con) (h : B.Atom) → F.term (type Γ h) ≡ Raw.classifier h
type-code Γ (B.K a b) = refl
type-code Γ (B.P a b) = refl
type-code Γ (B.S a b c) = refl
type-code Γ (B.I1 a) = refl
type-code Γ (B.I6 a b) = refl
type-code Γ (B.I7 a b) = refl
type-code Γ (B.P3 a b c) = refl

classifier : (Γ : M.Con) (h : B.Atom) → M.TmAt Γ (M.universe {Γ} (B.rank h))
classifier Γ h = M.embedAt {Γ = Γ} (M.universe {Γ} (B.rank h)) (type Γ h)
classifier-code : (Γ : M.Con) (h : B.Atom) → T.body (fst (classifier Γ h)) ≡ Raw.classifier h
classifier-code = type-code
