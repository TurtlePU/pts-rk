{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNativeAtomTyping where

-- The finite source atom table is realized by unchanged original Typ rules.
open import PTSPrelude
import CombinatoryStrongDeduction as Source
import CombinatoryAnnotatedCode as A
import CombinatoryRawBracket as Raw
import DependentBracketImages as Runtime
import NativeTyping as N
import NativeCombinators as SKP
import NativeCatalogueAtoms as Catalogue
import NativeCatalogueTelescope as Telescope
open import BoundedReduction using (U)
private variable n : Nat

expand : Source.Code n → N.Term n
expand t = Runtime.expand (Raw.erase t)

atom-typed : (Γ : N.Context n) (h : A.CatalogueAtom)
  → N.Typ Γ (expand (Source.atom h)) (expand (Source.classifier h))
atom-typed Γ (A.base (A.K a b)) = SKP.K-typed Γ a b
atom-typed Γ (A.base (A.P a b)) = SKP.P-typed Γ a b
atom-typed Γ (A.base (A.S a b c)) = SKP.S-typed Γ a b c
atom-typed Γ (A.classifier h) = Catalogue.classifier-typed Γ h
atom-typed Γ (A.stage s) = subst (N.Typ Γ (Telescope.subject s))
  (sym (Telescope.classifier-exact s)) (Telescope.scheme-typed Γ s)
atom-typed Γ (A.I1 a) = Catalogue.I1-typed Γ a
atom-typed Γ (A.I6 a b) = Catalogue.I6-typed Γ a b
atom-typed Γ (A.I7 a b) = Catalogue.I7-typed Γ a b
atom-typed Γ (A.P3 a b c) = Catalogue.P3-typed Γ a b c

classifier-typed : (Γ : N.Context n) (h : A.CatalogueAtom)
  → N.Typ Γ (expand (Source.classifier h)) (U (A.catalogue-rank h))
classifier-typed Γ (A.base (A.K a b)) = SKP.K-sorted Γ a b
classifier-typed Γ (A.base (A.P a b)) = SKP.P-sorted Γ a b
classifier-typed Γ (A.base (A.S a b c)) = SKP.S-sorted Γ a b c
classifier-typed Γ (A.classifier h) = N.universe _
classifier-typed Γ (A.stage s) = subst (N.Typ Γ (Telescope.subject (Telescope.classifier-code s)))
  (Telescope.classifier-type-exact s) (Telescope.scheme-typed Γ (Telescope.classifier-code s))
classifier-typed Γ (A.I1 a) = Catalogue.I1-sorted Γ a
classifier-typed Γ (A.I6 a b) = Catalogue.I6-sorted Γ a b
classifier-typed Γ (A.I7 a b) = Catalogue.I7-sorted Γ a b
classifier-typed Γ (A.P3 a b c) = Catalogue.P3-sorted Γ a
