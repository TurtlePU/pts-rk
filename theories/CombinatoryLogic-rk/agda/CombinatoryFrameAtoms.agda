{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryFrameAtoms where

-- All finite source atoms, with any ordinary guard proofs, are represented.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (isProp)
open import Cubical.Data.Unit using (isPropUnit)
import Cubical.HITs.PropositionalTruncation as Trunc
open Trunc using (∣_∣₁)
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryAnnotatedCode as Code
import CatalogueBasis as Basis
import SGuardIrrelevance as Guards
import CombinatoryStrongRepresentation as Representation
import CombinatoryRepresentationExistence as Exists
import CombinatoryRepresentationFrames as Frames
import CombinatoryFrameLeaves as Leaves
private module S = A.CatalogueSource

classifier-guards : (h : Basis.Atom) → isProp (C.ClassifierGuard h)
classifier-guards (Basis.K a b) = isPropUnit
classifier-guards (Basis.P a b) = isPropUnit
classifier-guards (Basis.S a b c) = Guards.guards-prop a b c
classifier-guards (Basis.I1 a) = isPropUnit
classifier-guards (Basis.I6 a b) = isPropUnit
classifier-guards (Basis.I7 a b) = isPropUnit
classifier-guards (Basis.P3 a b c) = isPropUnit

atom-guards : (h : Code.CatalogueAtom) → isProp (C.AtomGuard h)
atom-guards (Code.base (Code.K a b)) = isPropUnit
atom-guards (Code.base (Code.P a b)) = isPropUnit
atom-guards (Code.base (Code.S a b c)) = Guards.guards-prop a b c
atom-guards (Code.classifier h) = classifier-guards h
atom-guards (Code.stage s) = classifier-guards (C.Catalogue.head s)
atom-guards (Code.I1 a) = isPropUnit
atom-guards (Code.I6 a b) = isPropUnit
atom-guards (Code.I7 a b) = isPropUnit
atom-guards (Code.P3 a b c) = isPropUnit

closed : (h : Code.CatalogueAtom) (g : C.AtomGuard h)
  → Exists.Coded S.empty (C.atomTerm h g)
closed h g = subst (Exists.Coded S.empty)
  (sym (Representation.head h) ∙ cong (C.atomTerm h) (atom-guards h (Representation.guard h) g))
  ∣ S.atom h , S.closed-atom h ∣₁

atom : (h : Code.CatalogueAtom) (g : C.AtomGuard h) (F : Frames.Frame C.empty)
  → Frames.TmGraph (C.atomTerm h g) F
atom h g = Leaves.closed (C.atomTerm h g) (closed h g)
