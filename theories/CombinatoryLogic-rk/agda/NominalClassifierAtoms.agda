{-# OPTIONS --cubical --safe --guardedness #-}
module NominalClassifierAtoms where
open import PTSPrelude
open import NominalModel using (Model)
import NominalStructure
import CatalogueBasis as B
import NativeCatalogueAtoms as Raw

record Atoms (m : Model) : Set where
  open NominalStructure.Structure m
  field
    classifier : {Γ : Con} (h : B.Atom) → Tm Γ
    classifier-type : {Γ : Con} (h : B.Atom) → tyOf (classifier {Γ} h) ≡ (zero , universe (B.rank h))
    classifier-code : {Γ : Con} (h : B.Atom) → NominalStructure.body (classifier {Γ} h) ≡ Raw.classifier h
