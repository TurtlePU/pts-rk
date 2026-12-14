{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryClassifiers where

-- A uniform classifier table for the seven fixed source schemes. Only the
-- existing S coherence package is carried, and its independence is proved.
open import PTSPrelude
open import StrongCombinatory
open import CombinatoryTypeCodes
import CatalogueBasis as B
import SCanonical as SC
open import SGuardIrrelevance using (guards-prop)
open import Cubical.Data.Unit.Base using (tt)

canonical : (h : B.Atom) → ClassifierGuard h
canonical (B.K a b) = tt
canonical (B.P a b) = tt
canonical (B.S a b c) = SC.Canonical.canonical a b c
canonical (B.I1 a) = tt
canonical (B.I6 a b) = tt
canonical (B.I7 a b) = tt
canonical (B.P3 a b c) = tt

code : B.Atom → Tm empty
code h = classifier h (canonical h)

code-typed : (h : B.Atom) → tyOf (code h) ≡ (zero , U (B.rank h))
code-typed h = refl

code-decodes : (h : B.Atom)
  → El (B.rank h) (code h) (code-typed h) ≡ classifierType h (canonical h)
code-decodes h = decode-classifier h (canonical h) (code-typed h)

code-guard-independent : (h : B.Atom) (p q : ClassifierGuard h)
  → classifier h p ≡ classifier h q
code-guard-independent (B.K a b) tt tt = refl
code-guard-independent (B.P a b) tt tt = refl
code-guard-independent (B.S a b c) p q = cong (classifier (B.S a b c)) (guards-prop a b c p q)
code-guard-independent (B.I1 a) tt tt = refl
code-guard-independent (B.I6 a b) tt tt = refl
code-guard-independent (B.I7 a b) tt tt = refl
code-guard-independent (B.P3 a b c) tt tt = refl

-- The table computes a real source TypeCode, rather than demanding an
-- arbitrary quoteTy operation or a proof of its desired conclusion.
quoted : (h : B.Atom) → TypeCode (classifierType h (canonical h))
quoted h = encoded (code h) (code-typed h) (code-decodes h)
