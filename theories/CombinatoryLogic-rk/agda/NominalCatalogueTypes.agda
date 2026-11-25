{-# OPTIONS --cubical --safe --guardedness #-}
module NominalCatalogueTypes where
open import PTSPrelude
open import NominalModel using (Model)
open import NominalModelCodes using (CodeLaws)
import NominalModelCodes as Codes
import NominalStructure
import NominalOperations as N
import NormalizedCatalogueAtoms as Atoms
import NormalizedFamilies as F
import NormalizedNaturalModel as Native
import NativeCatalogueAtoms as Raw
import NativeIdentityCatalogue as Identity
import CatalogueBasis as Basis
import BoundedReduction as R

module Types (m : Model) where
  open NominalStructure.Structure m
  I1Type : {Γ : Con} (a : Nat) → Ty Γ (Basis.rank (Basis.I1 a))
  I1Type a = Pi (universe a) (Pi (varEl a) (subTy (varEl a) (wk (varEl a))))
  I6Type : {Γ : Con} (a : Nat) → Ty Γ 1
  I6Type a = Pi (universe a) (universe (suc a))
  I7Type : {Γ : Con} (a : Nat) → Ty Γ (suc a)
  I7Type a = Pi (universe a) (Pi (varEl a) (universe zero))
  P3Type : {Γ : Con} (a : Nat) → Ty Γ 1
  P3Type a = Pi (universe a) (universe (suc (suc a)))

module Comparison (m : Model) (laws : CodeLaws m) where
  open NominalStructure.Structure m
  open NominalStructure using (code)
  open Codes.Laws m laws
  open Types m
  abstract
    I1-code : {Γ : Con} (a : Nat) → code (I1Type {Γ} a) ≡ Identity.declared-type (Identity.I1 a)
    I1-code a = Pi-code (universe a) _ ∙ cong₂ R.pi (universe-code a)
      (Pi-code (varEl a) _ ∙ cong₂ R.pi (varEl-code a)
        (weaken-code (varEl a) (varEl a) ∙ cong R.shift (varEl-code a)))
    I6-code : {Γ : Con} (a : Nat) → code (I6Type {Γ} a) ≡ Identity.declared-type (Identity.I6 a zero)
    I6-code a = Pi-code (universe a) _ ∙ cong₂ R.pi (universe-code a) (universe-code (suc a))
    I7-code : {Γ : Con} (a : Nat) → code (I7Type {Γ} a) ≡ Identity.declared-type (Identity.I7 a zero)
    I7-code a = Pi-code (universe a) _ ∙ cong₂ R.pi (universe-code a)
      (Pi-code (varEl a) _ ∙ cong₂ R.pi (varEl-code a) (universe-code zero))
    P3-code : {Γ : Con} (a : Nat) → code (P3Type {Γ} a) ≡ Raw.P3Type a
    P3-code a = Pi-code (universe a) _ ∙ cong₂ R.pi (universe-code a) (universe-code (suc (suc a)))

    I1-agrees : {Γ : Con} (a : Nat) → I1Type {Γ} a ≡ N.ty (Atoms.I1Type (N.rawCon Γ) a)
    I1-agrees {Γ} a = cong (N.ty {Γ} {Basis.rank (Basis.I1 a)})
      (F.nf-path {Γ = Native.context (N.rawCon Γ)}
        {t = N.rawTy (I1Type {Γ} a)} {u = Atoms.I1Type (N.rawCon Γ) a} (I1-code a))
    I6-agrees : {Γ : Con} (a : Nat) → I6Type {Γ} a ≡ N.ty (Atoms.I6Type (N.rawCon Γ) a)
    I6-agrees {Γ} a = cong (N.ty {Γ} {1})
      (F.nf-path {Γ = Native.context (N.rawCon Γ)}
        {t = N.rawTy (I6Type {Γ} a)} {u = Atoms.I6Type (N.rawCon Γ) a} (I6-code a))
    I7-agrees : {Γ : Con} (a : Nat) → I7Type {Γ} a ≡ N.ty (Atoms.I7Type (N.rawCon Γ) a)
    I7-agrees {Γ} a = cong (N.ty {Γ} {suc a})
      (F.nf-path {Γ = Native.context (N.rawCon Γ)}
        {t = N.rawTy (I7Type {Γ} a)} {u = Atoms.I7Type (N.rawCon Γ) a} (I7-code a))
    P3-agrees : {Γ : Con} (a : Nat) → P3Type {Γ} a ≡ N.ty (Atoms.P3Type (N.rawCon Γ) a)
    P3-agrees {Γ} a = cong (N.ty {Γ} {1})
      (F.nf-path {Γ = Native.context (N.rawCon Γ)}
        {t = N.rawTy (P3Type {Γ} a)} {u = Atoms.P3Type (N.rawCon Γ) a} (P3-code a))
