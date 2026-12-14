{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalCatalogueProofs where

open import PTSPrelude
import CatalogueBasis as B
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryCanonicalAtoms as Atoms
import CombinatoryCanonicalAtomsProofs as AP
import CombinatoryCanonicalStages as Stages
import CombinatoryCanonicalStagesProofs as SP
import CombinatoryCanonicalCatalogue as Catalogue
import CombinatoryPrefixReannotation as Prefix
import CombinatoryRawBracket as Raw
import DependentBracketImages as I
import DependentStrongImages as S
import BoundedReduction as R
private module T = A.Syntax A.CatalogueAtom

module Checked
  (basis : B.Atom → T.Code zero) (classifier : B.Atom → T.Code zero) (stage : St.Scheme → T.Code zero)
  (basis-strong : ∀ h → S.Strong (Raw.erase (basis h)))
  (classifier-strong : ∀ h → S.Strong (Raw.erase (classifier h)))
  (stage-strong : ∀ s → S.Strong (Raw.erase (stage s)))
  (basis-forward : ∀ h → R.Steps (I.expand (Raw.erase (basis h)))
    (I.expand (Raw.atom-code (Prefix.label (Prefix.original h)))))
  (classifier-forward : ∀ h → R.Steps (I.expand (Raw.erase (classifier h)))
    (I.expand (Raw.atom-code (A.classifier h))))
  (stage-forward : ∀ s → R.Steps (I.expand (Raw.erase (stage s)))
    (I.expand (Raw.atom-code (A.stage s)))) where
  private module Codes = Catalogue.WithBuilders basis classifier stage

  strong : ∀ h → S.Strong (Raw.erase (Codes.canonical h))
  strong (A.base (A.K a b)) = basis-strong (B.K a b)
  strong (A.base (A.P a b)) = basis-strong (B.P a b)
  strong (A.base (A.S a b c)) = basis-strong (B.S a b c)
  strong (A.classifier h) = classifier-strong h
  strong (A.stage s) = stage-strong s
  strong (A.I1 a) = basis-strong (B.I1 a)
  strong (A.I6 a b) = basis-strong (B.I6 a b)
  strong (A.I7 a b) = basis-strong (B.I7 a b)
  strong (A.P3 a b c) = basis-strong (B.P3 a b c)

  forward : ∀ h → R.Steps (I.expand (Raw.erase (Codes.canonical h))) (I.expand (Raw.atom-code h))
  forward (A.base (A.K a b)) = basis-forward (B.K a b)
  forward (A.base (A.P a b)) = basis-forward (B.P a b)
  forward (A.base (A.S a b c)) = basis-forward (B.S a b c)
  forward (A.classifier h) = classifier-forward h
  forward (A.stage s) = stage-forward s
  forward (A.I1 a) = basis-forward (B.I1 a)
  forward (A.I6 a b) = basis-forward (B.I6 a b)
  forward (A.I7 a b) = basis-forward (B.I7 a b)
  forward (A.P3 a b c) = basis-forward (B.P3 a b c)

strong = Checked.strong Atoms.basis Stages.classifier Stages.stage
  AP.basis-strong SP.classifier-strong SP.stage-strong
  AP.basis-forward SP.classifier-forward SP.stage-forward
forward = Checked.forward Atoms.basis Stages.classifier Stages.stage
  AP.basis-strong SP.classifier-strong SP.stage-strong
  AP.basis-forward SP.classifier-forward SP.stage-forward
