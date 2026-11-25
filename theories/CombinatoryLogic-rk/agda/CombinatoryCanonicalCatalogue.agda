{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalCatalogue where

-- Total finite atom reconstruction. All outputs are annotated source programs;
-- no native term, native evaluator, or typing derivation is an input.
open import PTSPrelude
import CatalogueBasis as B
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryCanonicalAtoms as Atoms
import CombinatoryCanonicalStages as Stages
private module T = A.Syntax A.CatalogueAtom

module WithBuilders (basis : B.Atom → T.Code zero)
  (classifier : B.Atom → T.Code zero) (stage : St.Scheme → T.Code zero) where
  canonical : A.CatalogueAtom → T.Code zero
  canonical (A.base (A.K a b)) = basis (B.K a b)
  canonical (A.base (A.P a b)) = basis (B.P a b)
  canonical (A.base (A.S a b c)) = basis (B.S a b c)
  canonical (A.classifier h) = classifier h
  canonical (A.stage s) = stage s
  canonical (A.I1 a) = basis (B.I1 a)
  canonical (A.I6 a b) = basis (B.I6 a b)
  canonical (A.I7 a b) = basis (B.I7 a b)
  canonical (A.P3 a b c) = basis (B.P3 a b c)

canonical : A.CatalogueAtom → T.Code zero
canonical = WithBuilders.canonical Atoms.basis Stages.classifier Stages.stage
